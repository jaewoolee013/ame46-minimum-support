import Lean
import Chk41
/-! `cert41 P "…"` reads one certificate per line and hands the resulting proof terms to the kernel.
The reader has no logical role: a term that is not a proof of `Dead P q` is rejected by the kernel. -/
namespace D.L41
open Lean Elab Command
def lits (s : String) : Expr :=
  let nat := mkConst ``Nat
  let l := if s.isEmpty then [] else (s.splitOn ",").map String.toNat!
  l.foldr (fun n e => mkApp3 (mkConst ``List.cons [levelZero]) nat (mkRawNatLit n) e)
    (mkApp (mkConst ``List.nil [levelZero]) nat)
def hexd (c : Char) : Nat := if c.toNat ≥ 97 then c.toNat - 87 else c.toNat - 48
def hexv (s : String) : Nat := s.foldl (fun a c => a * 16 + hexd c) 0
/-- weights are printed with 8-bit digits and stored with 12-bit digits -/
def widen (y : Nat) : Nat := Id.run do
  let mut y := y
  let mut r := 0
  let mut sh := 0
  while y != 0 do
    r := r ||| ((y &&& 255) <<< sh)
    y := y >>> 8
    sh := sh + 12
  return r
partial def readC (t : Array String) (i0 : Nat) : Except String (Expr × Nat) := do
  let nl (n : Nat) : Expr := mkRawNatLit n
  let mut i := i0
  let mut pre : Array (Expr → Expr) := #[]
  let mut go := true
  while go do
    let w := t[i]!
    let num (j : Nat) : Expr := nl t[i+j]!.toNat!
    let flag (j : Nat) : Expr := mkConst (if t[i+j]! == "1" then ``Bool.true else ``Bool.false)
    let some (c,k) := (match w with
      | "0" => some (``Crt.z0,2) | "1" => some (``Crt.z1,3) | "2" => some (``Crt.z2,3) | "3" => some (``Crt.z3,4)
      | "4" => some (``Crt.z4,3) | "5" => some (``Crt.z5,4) | "6" => some (``Crt.z6,5) | "7" => some (``Crt.z7,4)
      | "R" => some (``Crt.zR,3) | "U" => some (``Crt.zU,3) | "8" => some (``Crt.z8,4) | "9" => some (``Crt.z9,7) | "H" => some (``Crt.zH,4)
      | "L" => some (``Crt.fx,3) | "M" => some (``Crt.fx,3) | _ => none) | go := false
    if w == "L" || w == "M" then
      let b := mkConst (if w == "M" then ``Bool.true else ``Bool.false)
      let y := nl (hexv t[i+2]!); let z := nl (widen (hexv t[i+3]!)); let x := num 1
      pre := pre.push fun e => mkApp5 (mkConst c) b x y z e
    else
      let args := (List.range k).map fun j =>
        if (w == "8" && j == 3) || (w == "9" && (j == 1 || j == 4)) || (w == "H" && j == 1) then flag (j+1) else num (j+1)
      pre := pre.push fun e => mkAppN (mkConst c) (args.toArray.push e)
    i := i+k+1
  let w := t[i]!
  let (e,z) ← (if w == "." then pure (mkConst ``Crt.dead,i+1)
    else if w == "K" || w == "N" then
      let b := mkConst (if w == "N" then ``Bool.true else ``Bool.false)
      pure (mkApp4 (mkConst ``Crt.kl) b (nl t[i+1]!.toNat!) (nl (hexv t[i+2]!)) (nl (widen (hexv t[i+3]!))),i+4)
    else if w == "O" then pure (mkConst ``Crt.ov,i+1)
    else if w == "T" then pure (mkApp3 (mkConst ``Crt.tw) (nl t[i+1]!.toNat!) (nl t[i+2]!.toNat!) (nl t[i+3]!.toNat!),i+4)
    else if w == "i" then pure (mkApp (mkConst ``Crt.idr) (nl t[i+1]!.toNat!),i+2)
    else if w == "r" then
      pure (mkApp4 (mkConst ``Crt.ref) (nl t[i+1]!.toNat!) (nl t[i+2]!.toNat!) (nl t[i+3]!.toNat!) (nl (hexv t[i+4]!)),i+5)
    else if w == "d" || w == "f" then do
      let n := nl t[i+1]!.toNat!
      let (a,j) ← readC t (i+2)
      let (b,k) ← readC t j
      pure (mkApp3 (mkConst (if w == "d" then ``Crt.sD else ``Crt.sF)) n a b,k)
    else throw s!"bad token {w}" : Except String (Expr × Nat))
  return (pre.foldr (fun f e => f e) e,z)
syntax (name := certNodes) "cert41" ident str : command
@[command_elab certNodes] def elabCert : CommandElab := fun stx => do
  let ns := stx[1].getId
  let P := mkConst (← liftCoreM <| realizeGlobalConstNoOverload stx[1])
  let some src := stx[2].isStrLit? | throwUnsupportedSyntax
  let req := mkConst ``Req
  let bool := mkConst ``Bool
  let tt := mkConst ``Bool.true
  let base := (← getCurrNamespace) ++ ns
  for line in src.splitOn "\n" do
    if line.isEmpty then continue
    let f := (line.splitOn "|").toArray
    unless f.size == 8 do throwError "bad line"
    let id := f[0]!
    let qn := base ++ Name.mkSimple ("q" ++ id)
    let q := mkConst qn
    let v := mkApp5 (mkConst ``Req.mk) (lits f[1]!) (lits f[2]!) (lits f[3]!) (lits f[4]!) (lits f[5]!)
    liftCoreM <| addDecl <| .defnDecl { name := qn, levelParams := [], type := req, value := v, hints := .abbrev, safety := .safe }
    let refs := if f[6]!.isEmpty then [] else (f[6]!).splitOn ","
    let (qs,hq) := refs.foldr (fun r (qs,hq) =>
      let c := mkConst (base ++ Name.mkSimple ("q" ++ r))
      let h := mkConst (base ++ Name.mkSimple ("n" ++ r))
      (mkApp3 (mkConst ``List.cons [levelZero]) req c qs, mkApp5 (mkConst ``D.L41.cons) P c qs h hq))
      (mkApp (mkConst ``List.nil [levelZero]) req,mkApp (mkConst ``D.L41.nil) P)
    let t := ((f[7]!).splitOn " ").toArray
    match readC t 0 with
    | .error e => throwError e
    | .ok (C,j) =>
      unless j + 1 == t.size do throwError "trailing text"
      let pf := mkApp6 (mkConst ``D.L41.check) P qs q C hq (mkApp2 (mkConst ``Eq.refl [levelOne]) bool tt)
      liftCoreM <| addDecl <| .thmDecl { name := base ++ Name.mkSimple ("n" ++ id), levelParams := [], type := mkApp2 (mkConst ``Dead) P q, value := pf }
end D.L41
