import Zed41
open Finset
namespace D.L41
set_option Elab.async false
set_option maxRecDepth 20000
noncomputable section
open Classical
variable {p : Par} {c : Conf} {s : St} {k : I} {w v : W} {κ : K6}
local macro "sel(" b:term "," x:term ")" : term => `(@Bool.rec (fun _ => Bool) false $x $b)

/-! Linear rule: `kl` closes the state, `fx` removes the words that are not tight. -/
def AA (m : Bool) (A D : Nat) : Nat := @Bool.rec (fun _ => Nat) A (minus A D) m
def RR (p : Par) (m : Bool) (al V D : Nat) : Nat := @Bool.rec (fun _ => Nat) (Nat.mul (Nat.mul 2 al) p.q)
  (Nat.add (Nat.mul al (Nat.sub p.X (dsum (Nat.land D ones))))
    (dsum (Nat.land (Nat.mul (Nat.land D ones) 4095) V))) m
def TT (p : Par) (m : Bool) (al V D β : Nat) : Nat := Nat.add (RR p m al V D) (Nat.mul 2 (capF p β))
def kl (p : Par) (m : Bool) (α β y : Nat) : K6 := fun A B D _ _ _ =>
  (fun al V => sel(incl (AA m A D) (under (flat al) 2048 V), sel(incl B (under (thrB p.K β) 2048 V),
    Nat.blt (TT p m al V D β) (Nat.mul 2 (ysum y))))) (Nat.mod α 2048) (val y)
def fx (p : Par) (m : Bool) (α β y : Nat) (κ : K6) : K6 := fun A B D F R U =>
  (fun al V => sel(incl (AA m A D) (under (flat al) 2048 V), sel(incl B (under (thrB p.K β) 2048 V),
    sel(Nat.beq (TT p m al V D β) (Nat.mul 2 (ysum y)),
      κ (minus A (AA m (under (flat al) 2047 V) D)) (minus B (under (thrB p.K β) 2047 V)) D F R U))))
    (Nat.mod α 2048) (val y)
theorem lpr_ok {m : Bool} {α β y : Nat}
    (a : incl (AA m s.A s.D) (under (flat (Nat.mod α 2048)) 2048 (val y)) = true)
    (b : incl s.B (under (thrB p.K β) 2048 (val y)) = true) :
    lpr p m α β y s = settle (TT p m (Nat.mod α 2048) (val y) s.D β) (Nat.mul 2 (ysum y))
      (AA m (under (flat (Nat.mod α 2048)) 2047 (val y)) s.D) (under (thrB p.K β) 2047 (val y)) s := by
  have e (X : Nat) : (bif m then minus X s.D else X) = AA m X s.D := by cases m <;> rfl
  have r (al V : Nat) : room p m al V s.D = RR p m al V s.D := by cases m <;> rfl
  unfold lpr
  rw [e,e,r,if_pos (by rw [Bool.and_eq_true]; exact ⟨a,b⟩),TT]
theorem not_dead (h : Sat c dead) : False := by
  have := dead_spec h
  have z : isDead dead = true := by decide +kernel
  rw [z] at this; exact Bool.noConfusion this
theorem fkl {m : Bool} {α β y : Nat} (g : Good p c) (h : Sat c s) (z : ap (kl p m α β y) s = true) : False := by
  obtain ⟨a,z⟩ := sel_spec z; obtain ⟨b,z⟩ := sel_spec z
  have q := slp (mode := m) (α := α) (β := β) (y := y) g h
  rw [lpr_ok a b,settle,z,cond_true] at q
  exact not_dead q
theorem ffx {m : Bool} {α β y : Nat} (g : Good p c) (h : Sat c s) (n : No c κ)
    (z : ap (fx p m α β y κ) s = true) : False := by
  obtain ⟨a,z⟩ := sel_spec z; obtain ⟨b,z⟩ := sel_spec z; obtain ⟨e,z⟩ := sel_spec z
  have q := slp (mode := m) (α := α) (β := β) (y := y) g h
  rw [lpr_ok a b,settle,e,cond_true] at q
  cases l : Nat.blt (TT p m (Nat.mod α 2048) (val y) s.D β) (Nat.mul 2 (ysum y)) with
  | true => rw [l,cond_true] at q; exact not_dead q
  | false => rw [l,cond_false] at q; exact n _ q z

def dq : K6 := fun A B D F R U =>
  @Bool.rec (fun _ => Bool) true (@Bool.rec (fun _ => Bool) true
    (@Bool.rec (fun _ => Bool) true false (Nat.beq (Nat.land (Nat.land R U) low216) 0))
    (incl (Nat.land F ones) B)) (incl (Nat.land D ones) A)
theorem fdq (h : Sat c s) (z : ap dq s = true) : False := by
  have d := dead_spec h
  have e : ap dq s = isDead s := by
    unfold isDead; show dq _ _ _ _ _ _ = _
    unfold dq
    cases incl (Nat.land s.D ones) s.A <;> cases incl (Nat.land s.F ones) s.B <;>
      cases Nat.beq (Nat.land (Nat.land s.R s.U) low216) 0 <;> rfl
  rw [e,d] at z; exact Bool.noConfusion z

def sDq (n : Nat) (a b : K6) : K6 := fun A B D F R U =>
  sel(lD n a A B D F R U, b (minus A (bw' n)) B D F R U)
def sFq (n : Nat) (a b : K6) : K6 := fun A B D F R U =>
  sel(lF n a A B D F R U, b A (minus B (bw' n)) D F R U)
theorem fsD {n : Nat} {a b : K6} (h : Sat c s) (ha : No c a) (hb : No c b)
    (z : ap (sDq (wm n) a b) s = true) : False := by
  obtain ⟨z1,z2⟩ := sel_spec z
  have z1 : ap (lD (wm n) a) s = true := z1
  rw [ap_lD] at z1
  rw [show wm n = ix (ofIx n) from (ix_mod n).symm] at z1 z2
  by_cases r : c.res (ofIx n)
  · exact ha _ (sat_learnD h r) z1
  · exact hb _ (sat_dropA h r) z2
theorem fsF {n : Nat} {a b : K6} (h : Sat c s) (ha : No c a) (hb : No c b)
    (z : ap (sFq (wm n) a b) s = true) : False := by
  obtain ⟨z1,z2⟩ := sel_spec z
  have z1 : ap (lF (wm n) a) s = true := z1
  rw [ap_lF] at z1
  rw [show wm n = ix (ofIx n) from (ix_mod n).symm] at z1 z2
  by_cases r : c.full (ofIx n)
  · exact ha _ (sat_learnF h r) z1
  · exact hb _ (sat_dropB h r) z2

/-! Loops over requirement lists. -/
def li (f : Nat → K6 → K6) (l : List Nat) (κ : K6) : K6 :=
  List.rec (motive := fun _ => K6) κ (fun n _ ih => f n ih) l
theorem ap_li {f : Nat → K6 → K6} {g : Nat → St → St} (e : ∀ n κ s, ap (f n κ) s = ap κ (g n s)) (κ : K6) :
    ∀ (l : List Nat) (s : St), ap (li f l κ) s = ap κ (loop g l s)
  | [], _ => rfl
  | n :: l, s => (e n (li f l κ) s).trans (ap_li e κ l (g n s))
def evq (f : Nat → Bool) (l : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun n _ ih => sel(f n,ih)) l
theorem evq_spec {f : Nat → Bool} : ∀ {l : List Nat}, evq f l = true → every f l = true
  | [], _ => rfl
  | n :: l, h => by
    obtain ⟨a,b⟩ := sel_spec h
    rw [every,a,evq_spec b]; rfl
def orq (f : Nat → Nat) (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun n _ ih => Nat.lor (bw' (f n)) ih) l
theorem orq_w : ∀ l, orq wm l = wbits l
  | [] => rfl
  | n :: l => by show Nat.lor _ (orq wm l) = _; rw [orq_w l]; rfl
theorem tk (m : Nat) : tt m = (kk m).val := rfl
def rR (m : Nat) (κ : K6) : K6 := fun A B D F R U =>
  κ A (minus B (mq (tt m) (rm36 m))) D F (Nat.lor R (b1 (pn (tt m) (rm36 m)))) U
def rU (m : Nat) (κ : K6) : K6 := fun A B D F R U =>
  κ (minus A (mq (tt m) (rm36 m))) B D F R (Nat.lor U (b1 (pn (tt m) (rm36 m))))
def rP (e m : Nat) (κ : K6) : K6 := fun A B D F R U =>
  κ (minus A (minus (mq (tt m) (rm36 m)) e)) B D F R U
def ini (q : Req) (κ : K6) : Bool :=
  ap (li (fun n => lD (wm n)) q.D (li (fun n => lF (wm n)) q.F (li rR q.R (li rU q.U (li (rP (orq wm q.D)) q.P κ))))) start
theorem ini_eq (q : Req) (κ : K6) : ini q κ = ap κ (init q) := by
  unfold ini
  rw [ap_li (g := fun n => learnD (wm n)) (fun n κ s => ap_lD _ _ _),
    ap_li (g := fun n => learnF (wm n)) (fun n κ s => ap_lF _ _ _),
    ap_li (g := fun m => setR (tt m) (rm36 m)) (fun n κ s => by unfold rR; rw [tk]; simp only [mq_eq]; rfl),
    ap_li (g := fun m => setU (tt m) (rm36 m)) (fun n κ s => by unfold rU; rw [tk]; simp only [mq_eq]; rfl),
    ap_li (g := fun m => cutA (minus (rmask (tt m) (rm36 m)) (wbits q.D)))
      (fun n κ s => by unfold rP; rw [tk]; simp only [mq_eq,orq_w]; rfl)]
  rfl

/-! References. -/
def pw (i : Nat) : Nat := Nat.land (Nat.shiftRight 0x010624d8 (Nat.mul 8 i)) 255
def rdq (i n : Nat) : Nat := Nat.mod (Nat.div n (pw i)) 6
theorem sr_lt (n j : Nat) : sr n j < 4 := Nat.mod_lt _ (by decide)
theorem rdq_eq {i : Nat} (h : i < 4) (n : Nat) : rdq i n = rdn i n := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · show n / 1 % 6 = n % 6; rw [Nat.div_one]
def gcq (src tab j n : Nat) : Nat :=
  (fun i => Nat.mod (Nat.mod (Nat.shiftRight tab (Nat.mul 3 (Nat.add (Nat.mul 6 i) (rdq i n)))) 8) 6) (sr src j)
def gwq (src tab n : Nat) : Nat :=
  Nat.add (Nat.mul 216 (gcq src tab 0 n)) (Nat.add (Nat.mul 36 (gcq src tab 1 n))
    (Nat.add (Nat.mul 6 (gcq src tab 2 n)) (gcq src tab 3 n)))
theorem gcq_eq (src inv tab j n : Nat) : gcq src tab j n = gc ⟨src,inv,tab⟩ j n := by
  unfold gcq; dsimp only; rw [rdq_eq (sr_lt _ _)]; rfl
theorem gwq_eq (src inv tab n : Nat) : gwq src tab n = gw ⟨src,inv,tab⟩ n := by
  unfold gwq gw; simp only [gcq_eq src inv]
theorem orq_g (src inv tab : Nat) : ∀ l, orq (gwq src tab) l = gmap ⟨src,inv,tab⟩ l
  | [] => rfl
  | n :: l => by
    show Nat.lor _ (orq (gwq src tab) l) = _
    rw [orq_g src inv tab l,gwq_eq src inv]; rfl
def a0 (t : Nat) : Nat := Nat.land (Nat.shiftRight 0x211000 (Nat.mul 4 t)) 15
def a1 (t : Nat) : Nat := Nat.land (Nat.shiftRight 0x332321 (Nat.mul 4 t)) 15
theorem a0_eq : ∀ k : I, a0 k.val = axn k.val false := by decide
theorem a1_eq : ∀ k : I, a1 k.val = axn k.val true := by decide
def fld (i j : Nat) : Nat := Nat.land (Nat.shiftRight 0x61b461b46190614816b461b4616c61241690166c61b4610016481624160061b4 (Nat.mul 16 (Nat.add (Nat.mul 4 i) j))) 65535
theorem fld_eq : ∀ i j : Fin 4, Nat.land (fld i.val j.val) 255 = 36 * (kdn i.val j.val).1 ∧
    Nat.land (Nat.shiftRight (fld i.val j.val) 8) 15 = (bif (kdn i.val j.val).2 then 1 else 6) ∧
    Nat.shiftRight (fld i.val j.val) 12 = (bif (kdn i.val j.val).2 then 6 else 1) ∧ (kdn i.val j.val).1 < 6 := by
  decide
/-- number of the image plane -/
def gpq (inv tab m : Nat) : Nat :=
  (fun f => Nat.add (Nat.land f 255) (Nat.add
      (Nat.mul (Nat.land (Nat.shiftRight f 8) 15) (Nat.mod (sig tab (a0 (tt m)) (Nat.div (rm36 m) 6)) 6))
      (Nat.mul (Nat.shiftRight f 12) (Nat.mod (sig tab (a1 (tt m)) (d6 (rm36 m))) 6))))
    (fld (sr inv (a0 (tt m))) (sr inv (a1 (tt m))))
theorem gpq_eq (src inv tab m : Nat) :
    gpq inv tab m = pb (gk ⟨src,inv,tab⟩ m).1 (gr ⟨src,inv,tab⟩ m) ∧ (gk ⟨src,inv,tab⟩ m).1 < 6 ∧
      gr ⟨src,inv,tab⟩ m < 36 := by
  have f := fld_eq ⟨_,sr_lt inv (axn (tt m) false)⟩ ⟨_,sr_lt inv (axn (tt m) true)⟩
  unfold gpq gr gk
  rw [tk,a0_eq,a1_eq,← tk]
  dsimp only at f ⊢
  obtain ⟨f1,f2,f3,f4⟩ := f
  rw [f1,f2,f3]
  have u := l6 (sig tab (axn (tt m) false) (Nat.div (rm36 m) 6))
  have v := l6 (sig tab (axn (tt m) true) (d6 (rm36 m)))
  generalize Nat.mod (sig tab (axn (tt m) false) (Nat.div (rm36 m) 6)) 6 = x at *
  generalize Nat.mod (sig tab (axn (tt m) true) (d6 (rm36 m))) 6 = y at *
  generalize kdn _ _ = z at *
  obtain ⟨z,b⟩ := z
  dsimp only at f4 ⊢
  cases b <;> simp only [cond_true,cond_false,spn,pb,Nat.add_eq,Nat.mul_eq] <;> refine ⟨?_,f4,?_⟩ <;> omega
def rowP (n : Nat) : Nat := mq (Nat.div n 36) (Nat.mod n 36)
theorem rowP_eq {t r : Nat} (h : t < 6) (l : r < 36) : rowP (pb t r) = rmask t r := by
  have e : pb t r / 36 = t := by unfold pb; omega
  have f : pb t r % 36 = r := by unfold pb; omega
  show mq (pb t r / 36) (pb t r % 36) = _
  rw [e,f]; exact mq_eq ⟨t,h⟩ r
def mtq (src inv tab : Nat) (q : Req) : K6 := fun A _ D F R U =>
  sel(evq (fun n => tb D (Nat.mul 12 (gwq src tab n))) q.D, sel(evq (fun n => tb F (Nat.mul 12 (gwq src tab n))) q.F,
  sel(evq (fun m => tb R (gpq inv tab m)) q.R, sel(evq (fun m => tb U (gpq inv tab m)) q.U,
  evq (fun m => incl (Nat.land (Nat.land A ones) (rowP (gpq inv tab m))) (orq (gwq src tab) q.D)) q.P))))
theorem mtq_spec {src inv tab : Nat} {q : Req} (h : ap (mtq src inv tab q) s = true) :
    meetsReq ⟨src,inv,tab⟩ q s = true := by
  obtain ⟨h1,h⟩ := sel_spec h; obtain ⟨h2,h⟩ := sel_spec h; obtain ⟨h3,h⟩ := sel_spec h; obtain ⟨h4,h5⟩ := sel_spec h
  have h1 := evq_spec h1; have h2 := evq_spec h2; have h3 := evq_spec h3; have h4 := evq_spec h4; have h5 := evq_spec h5
  have e : ∀ n, gwq src tab n = _ := gwq_eq src inv tab
  have g : ∀ m, gpq inv tab m = _ := fun m => (gpq_eq src inv tab m).1
  have r : ∀ m, rowP (gpq inv tab m) = rmask (gk ⟨src,inv,tab⟩ m).1 (gr ⟨src,inv,tab⟩ m) := fun m => by
    have z := gpq_eq src inv tab m
    rw [z.1,rowP_eq z.2.1 z.2.2]
  simp only [e] at h1 h2
  simp only [r,orq_g src inv] at h5
  simp only [g] at h3 h4
  unfold meetsReq
  simp only [Bool.and_eq_true]
  exact ⟨h1,h2,h3,h4,h5⟩

def perm6 (tab i : Nat) : Bool := Nat.beq
  (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (b1 (sig tab i 0)) (b1 (sig tab i 1))) (b1 (sig tab i 2))) (b1 (sig tab i 3)))
    (b1 (sig tab i 4))) (b1 (sig tab i 5))) 63
theorem perm6_spec {tab i : Nat} (h : perm6 tab i = true) : (∀ x : I, sig tab i x.val < 6) ∧
    ∀ x : I, ∃ z : I, sig tab i z.val = x.val := by
  have e := Nat.eq_of_beq_eq_true h
  have t (m : Nat) : Nat.testBit 63 m = (decide (sig tab i 0 = m) || decide (sig tab i 1 = m) || decide (sig tab i 2 = m) ||
      decide (sig tab i 3 = m) || decide (sig tab i 4 = m) || decide (sig tab i 5 = m)) := by
    rw [← e]; simp only [or_tb,b1_eq,bit_tb]
  constructor
  · intro x
    have : Nat.testBit 63 (sig tab i x.val) = true := by rw [t]; fin_cases x <;> simp
    by_contra l
    rw [show (63:Nat) = 2^6-1 from rfl,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at this; exact l this
  · intro x
    have : Nat.testBit 63 x.val = true := by
      rw [show (63:Nat) = 2^6-1 from rfl,Nat.testBit_two_pow_sub_one]; exact decide_eq_true x.isLt
    rw [t] at this
    simp only [Bool.or_eq_true,decide_eq_true_eq] at this
    rcases this with ((((q|q)|q)|q)|q)|q
    · exact ⟨0,q⟩
    · exact ⟨1,q⟩
    · exact ⟨2,q⟩
    · exact ⟨3,q⟩
    · exact ⟨4,q⟩
    · exact ⟨5,q⟩
def okq (K : List Nat) (src inv tab : Nat) : Bool :=
  sel(Nat.beq (sr inv (sr src 0)) 0, sel(Nat.beq (sr inv (sr src 1)) 1, sel(Nat.beq (sr inv (sr src 2)) 2,
  sel(Nat.beq (sr inv (sr src 3)) 3, sel(perm6 tab 0, sel(perm6 tab 1, sel(perm6 tab 2, sel(perm6 tab 3,
  @Bool.rec (fun _ => Bool) true sel(Nat.beq (sr src 0) 0,
    sel(Nat.beq (gd K (sig tab 0 0)) (gd K 0), sel(Nat.beq (gd K (sig tab 0 1)) (gd K 1),
    sel(Nat.beq (gd K (sig tab 0 2)) (gd K 2), sel(Nat.beq (gd K (sig tab 0 3)) (gd K 3),
    sel(Nat.beq (gd K (sig tab 0 4)) (gd K 4), Nat.beq (gd K (sig tab 0 5)) (gd K 5)))))))
    (isK K)))))))))
theorem okq_spec {K : List Nat} (hK : isK K = true → ∀ x : I, gd K x.val = K.getD x.val 0) {src inv tab : Nat}
    (h : okq K src inv tab = true) : G.ok ⟨src,inv,tab⟩ K = true := by
  obtain ⟨i0,h⟩ := sel_spec h; obtain ⟨i1,h⟩ := sel_spec h; obtain ⟨i2,h⟩ := sel_spec h; obtain ⟨i3,h⟩ := sel_spec h
  obtain ⟨p0,h⟩ := sel_spec h; obtain ⟨p1,h⟩ := sel_spec h; obtain ⟨p2,h⟩ := sel_spec h; obtain ⟨p3,h⟩ := sel_spec h
  have i (j : Fin 4) : sr inv (sr src j.val) = j.val := by
    fin_cases j
    · exact Nat.eq_of_beq_eq_true i0
    · exact Nat.eq_of_beq_eq_true i1
    · exact Nat.eq_of_beq_eq_true i2
    · exact Nat.eq_of_beq_eq_true i3
  let A : Fin 4 → Fin 4 := fun j => ⟨sr src j.val,sr_lt _ _⟩
  let B : Fin 4 → Fin 4 := fun j => ⟨sr inv j.val,sr_lt _ _⟩
  have li : Function.LeftInverse B A := fun j => Fin.ext (i j)
  have ri (j : Fin 4) : sr src (sr inv j.val) = j.val := by
    obtain ⟨z,e⟩ := (Finite.injective_iff_surjective.mp li.injective) j
    have q : B j = z := by rw [← e]; exact li z
    have : A (B j) = j := by rw [q,e]
    exact congrArg Fin.val this
  have q (j : Fin 4) : perm6 tab j.val = true := by
    fin_cases j
    · exact p0
    · exact p1
    · exact p2
    · exact p3
  have mk4' {f : Nat → Bool} (g : ∀ j : Fin 4, f j.val = true) : all4 f = true := by
    have a := g 0; have b := g 1; have c := g 2; have d := g 3
    change f 0 = true at a; change f 1 = true at b; change f 2 = true at c; change f 3 = true at d
    rw [all4,a,b,c,d]; rfl
  have mk6 {f : Nat → Bool} (g : ∀ j : I, f j.val = true) : all6' f = true := by
    have a := g 0; have b := g 1; have c := g 2; have d := g 3; have e := g 4; have l := g 5
    change f 0 = true at a; change f 1 = true at b; change f 2 = true at c; change f 3 = true at d
    change f 4 = true at e; change f 5 = true at l
    rw [all6',a,b,c,d,e,l]; rfl
  rw [G.ok,Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨mk4' fun j => ?_,mk4' fun j => mk6 fun x => ?_,?_⟩
  · rw [Bool.and_eq_true]
    exact ⟨by rw [Nat.beq_eq]; exact i j,by rw [Nat.beq_eq]; exact ri j⟩
  · obtain ⟨lt,su⟩ := perm6_spec (q j)
    rw [Bool.and_eq_true]
    refine ⟨Nat.ble_eq_true_of_le (Nat.le_of_lt_succ (lt x)),?_⟩
    show tb (Nat.lor (bit (sig tab j.val 0)) (Nat.lor (bit (sig tab j.val 1))
        (Nat.lor (bit (sig tab j.val 2)) (Nat.lor (bit (sig tab j.val 3)) (Nat.lor (bit (sig tab j.val 4))
          (bit (sig tab j.val 5))))))) x.val = true
    simp only [tb_eq,or_tb,bit_tb,Bool.or_eq_true,decide_eq_true_eq]
    obtain ⟨z,e⟩ := su x
    fin_cases z
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))
  · cases z : isK K
    · rfl
    · rw [z] at h
      obtain ⟨k,h⟩ := sel_spec h; obtain ⟨k0,h⟩ := sel_spec h; obtain ⟨k1,h⟩ := sel_spec h
      obtain ⟨k2,h⟩ := sel_spec h; obtain ⟨k3,h⟩ := sel_spec h; obtain ⟨k4,k5⟩ := sel_spec h
      rw [Bool.not_true,Bool.false_or,Bool.and_eq_true]
      refine ⟨k,mk6 fun x => ?_⟩
      have lt := (perm6_spec (q 0)).1
      have e : Nat.beq (gd K (sig tab 0 x.val)) (gd K x.val) = true → Nat.beq (K.getD (sig tab 0 x.val) 0) (K.getD x.val 0) = true := by
        rw [hK z x,show gd K (sig tab 0 x.val) = K.getD (sig tab 0 x.val) 0 from hK z ⟨_,lt x⟩]; exact id
      apply e
      fin_cases x
      · exact k0
      · exact k1
      · exact k2
      · exact k3
      · exact k4
      · exact k5
def rfq (K : List Nat) (src inv tab : Nat) (q : Req) : K6 := fun A B D F R U =>
  sel(okq K src inv tab, mtq src inv tab q A B D F R U)
theorem frf {src inv tab : Nat} {q : Req} (d : Dead p q) (g : Good p c) (h : Sat c s)
    (z : ap (rfq p.K src inv tab q) s = true) : False := by
  obtain ⟨a,b⟩ := sel_spec z
  exact sat_ref d (okq_spec (fun i => gd_eq g (by intro z; rw [z] at i; exact Bool.noConfusion i)) a) (mtq_spec b) g h
/-- the same requirement without relabelling -/
def idq (q : Req) : K6 := fun A _ D F R U =>
  sel(evq (fun n => tb D (Nat.mul 12 (wm n))) q.D, sel(evq (fun n => tb F (Nat.mul 12 (wm n))) q.F,
  sel(evq (fun m => tb R (pn (tt m) (rm36 m))) q.R, sel(evq (fun m => tb U (pn (tt m) (rm36 m))) q.U,
  evq (fun m => incl (Nat.land (Nat.land A ones) (mq (tt m) (rm36 m))) (orq wm q.D)) q.P))))
theorem in_row' (h : Sat c s) (a : pr k w = r) (f : c.res w) :
    (Nat.land (Nat.land s.A ones) (rmask k.val (idx r))).testBit (pos w) = true := by
  rw [and_tb,and_tb,h.a _ f,ones_lan,lan_pos fun _ => by omega]
  have s := slot_pr k w
  rw [a] at s; rw [← s]
  show (true && true && ((cp _) <<< (ro _ _)).testBit _) = true
  rw [Nat.testBit_shiftLeft,pos_slot,Nat.add_sub_cancel_left,cp_co]
  simp
theorem fid {q : Req} (d : Dead p q) (g : Good p c) (h : Sat c s) (z : ap (idq q) s = true) : False := by
  obtain ⟨h1,z⟩ := sel_spec z; obtain ⟨h2,z⟩ := sel_spec z; obtain ⟨h3,z⟩ := sel_spec z; obtain ⟨h4,h5⟩ := sel_spec z
  have wn' (n : Nat) : Nat.mul 12 (wm n) = pos (ofIx n) := by unfold pos; rw [ix_mod]; rfl
  have r' (m : Nat) : rm36 m = idx (rr m) := (idx_rr m).symm
  refine d c g ⟨fun n i => ?_,fun n i => ?_,fun n i => ?_,fun n i => ?_,fun n i w a r => ?_⟩
  · have := every_spec (evq_spec h1) n i
    rw [tb_eq,wn'] at this; exact h.d _ this
  · have := every_spec (evq_spec h2) n i
    rw [tb_eq,wn'] at this; exact h.f _ this
  · have := every_spec (evq_spec h3) n i
    rw [tb_eq,r'] at this; exact h.r _ _ this
  · have := every_spec (evq_spec h4) n i
    rw [tb_eq,r'] at this; exact h.u _ _ this
  · have := every_spec (evq_spec h5) n i
    rw [r',tk,mq_eq,orq_w] at this
    exact wbits_spec.mp (incl_tb this (in_row' h a r))

/-! Certificates and the run. -/
inductive Crt where
  | dead : Crt
  | z0 : Nat → Nat → Crt → Crt
  | z1 : Nat → Nat → Nat → Crt → Crt
  | z2 : Nat → Nat → Nat → Crt → Crt
  | z3 : Nat → Nat → Nat → Nat → Crt → Crt
  | z4 : Nat → Nat → Nat → Crt → Crt
  | z5 : Nat → Nat → Nat → Nat → Crt → Crt
  | z6 : Nat → Nat → Nat → Nat → Nat → Crt → Crt
  | z7 : Nat → Nat → Nat → Nat → Crt → Crt
  | z8 : Nat → Nat → Nat → Bool → Crt → Crt
  | z9 : Nat → Bool → Nat → Nat → Bool → Nat → Nat → Crt → Crt
  | zR : Nat → Nat → Nat → Crt → Crt
  | zU : Nat → Nat → Nat → Crt → Crt
  | kl : Bool → Nat → Nat → Nat → Crt
  | fx : Bool → Nat → Nat → Nat → Crt → Crt
  | sD : Nat → Crt → Crt → Crt
  | sF : Nat → Crt → Crt → Crt
  | idr : Nat → Crt
  | ref : Nat → Nat → Nat → Nat → Crt
  | zH : Nat → Bool → Nat → Nat → Crt → Crt
  | ov : Crt
  | tw : Nat → Nat → Nat → Crt
def nth (qs : List Req) (f : Req → Bool) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => false)
    (fun q _ ih j => @Nat.rec (fun _ => Bool) (f q) (fun i _ => ih i) j) qs
theorem nth_spec {f : Req → Bool} : ∀ {qs : List Req} {j : Nat}, nth qs f j = true → ∃ q ∈ qs, f q = true
  | [], _, h => Bool.noConfusion h
  | q :: _, 0, h => ⟨q,List.mem_cons_self,h⟩
  | _ :: qs, j+1, h => by
    obtain ⟨r,m,e⟩ := nth_spec (qs := qs) (j := j) h
    exact ⟨r,List.mem_cons_of_mem _ m,e⟩
def exq (p : Par) (qs : List Req) (C : Crt) : K6 :=
  Crt.rec (motive := fun _ => K6) dq
    (fun t r _ ih => z0 (d6 t) (rm36 r) ih)
    (fun t r a _ ih => z1 (d6 t) (rm36 r) (rm36 a) ih)
    (fun t r a _ ih => z2 (d6 t) (rm36 r) (rm36 a) ih)
    (fun t r a b _ ih => z3 (d6 t) (rm36 r) (rm36 a) (rm36 b) ih)
    (fun t r a _ ih => z4 (d6 t) (rm36 r) (rm36 a) ih)
    (fun t r s a _ ih => z5 (d6 t) (rm36 r) (rm36 s) (rm36 a) ih)
    (fun t r s a b _ ih => z6 (d6 t) (rm36 r) (rm36 s) (rm36 a) (rm36 b) ih)
    (fun t r a b _ ih => z7 p.thin (d6 t) (rm36 r) (rm36 a) (rm36 b) ih)
    (fun t r a e _ ih => z8 p.thin (d6 t) (rm36 r) (rm36 a) e ih)
    (fun t e x t' e' y' y _ ih => z9 p.all p.lo (d6 t) e (d6 x) (d6 t') e' (d6 y') (d6 y) ih)
    (fun t x y _ ih => zR p.K (d6 t) (d6 x) (d6 y) ih)
    (fun t x y _ ih => zU p.K (d6 t) (d6 x) (d6 y) ih)
    (fun m α β y => kl p m α β y)
    (fun m α β y _ ih => fx p m α β y ih)
    (fun n _ _ ia ib => sDq (wm n) ia ib)
    (fun n _ _ ia ib => sFq (wm n) ia ib)
    (fun j A B D F R U => nth qs (fun q => idq q A B D F R U) j)
    (fun j src inv tab A B D F R U => nth qs (fun q => rfq p.K src inv tab q A B D F R U) j)
    (fun t e x y _ ih => zH p.hi (d6 t) e (d6 x) (d6 y) ih)
    (ovq p.X)
    (fun i x y A B D F R U => @Bool.rec (fun _ => Bool) (twq (Nat.mod i 4) (d6 x) (d6 y) A B D F R U) false
      (Nat.beq (d6 x) (d6 y))) C
def cI (m : Nat) : I := ⟨m % 6,Nat.mod_lt _ (by decide)⟩
theorem exq_sound {qs : List Req} (hq : ∀ q ∈ qs, Dead p q) (g : Good p c) (C : Crt) : No c (exq p qs C) := by
  have r' (m : Nat) : rm36 m = idx (rr m) := (idx_rr m).symm
  have t' (m : Nat) : d6 m = (⟨m % 6,Nat.mod_lt _ (by decide)⟩ : I).val := rfl
  induction C with
  | dead => exact fun s h z => fdq h z
  | z0 t r _ ih => intro s h z; exact f0 (k := cI t) (r := rr r) h ih (by rw [← r']; exact z)
  | z1 t r a _ ih => intro s h z; exact f1 (k := cI t) (r := rr r) (a := rr a) h ih (by rw [← r',← r']; exact z)
  | z2 t r a _ ih => intro s h z; exact f2 (k := cI t) (r := rr r) (a := rr a) h ih (by rw [← r',← r']; exact z)
  | z3 t r a b _ ih => intro s h z; exact f3 (k := cI t) (r := rr r) (a := rr a) (b := rr b) h ih (by rw [← r',← r',← r']; exact z)
  | z4 t r a _ ih => intro s h z; exact f4 (k := cI t) (r := rr r) (a := rr a) h ih (by rw [← r',← r']; exact z)
  | z5 t r u a _ ih => intro s h z; exact f5 (k := cI t) (r := rr r) (t := rr u) (a := rr a) h ih (by rw [← r',← r',← r']; exact z)
  | z6 t r u a b _ ih => intro s h z; exact f6 (k := cI t) (r := rr r) (t := rr u) (a := rr a) (b := rr b) h ih (by rw [← r',← r',← r',← r']; exact z)
  | z7 t r a b _ ih => intro s h z; exact f7 (k := cI t) (r := rr r) (a := rr a) (b := rr b) h ih g (by rw [← r',← r',← r']; exact z)
  | z8 t r a e _ ih => intro s h z; exact f8 (k := cI t) (r := rr r) (a := rr a) h ih g (by rw [← r',← r']; exact z)
  | z9 t e x u e' y' y _ ih =>
    intro s h z; exact f9 (k := cI t) (x := cI x) (y := cI y) (k' := cI u) (x' := cI y') h ih g z
  | zR t x y _ ih => intro s h z; exact fR (k := cI t) (x := cI x) (y := cI y) h ih g z
  | zU t x y _ ih => intro s h z; exact fU (k := cI t) (x := cI x) (y := cI y) h ih g z
  | kl m α β y => intro s h z; exact fkl g h z
  | fx m α β y _ ih => intro s h z; exact ffx g h ih z
  | sD n _ _ ia ib => intro s h z; exact fsD h ia ib z
  | sF n _ _ ia ib => intro s h z; exact fsF h ia ib z
  | idr j =>
    intro s h z
    obtain ⟨q,m,e⟩ := nth_spec (f := fun q => ap (idq q) s) z
    exact fid (hq q m) g h e
  | ref j src inv tab =>
    intro s h z
    obtain ⟨q,m,e⟩ := nth_spec (f := fun q => ap (rfq p.K src inv tab q) s) z
    exact frf (hq q m) g h e
  | zH t e x y _ ih => intro s h z; exact fH (k := cI t) (x := cI x) (y := cI y) g h ih z
  | ov => intro s h z; exact fov g h z
  | tw i x y =>
    intro s h z
    obtain ⟨n,z⟩ := non_spec (b := Nat.beq (d6 x) (d6 y)) z
    refine ftw (i := ⟨i%4,Nat.mod_lt _ (by decide)⟩) (x := cI x) (y := cI y) g h (fun e => ?_) z
    have := congrArg Fin.val e
    rw [show Nat.beq (d6 x) (d6 y) = true from (Nat.beq_eq ▸ this : _)] at n
    exact Bool.noConfusion n
theorem check {p : Par} (qs : List Req) (q : Req) (C : Crt) (hq : ∀ r ∈ qs, Dead p r)
    (e : ini q (exq p qs C) = true) : Dead p q := fun _ g h => by
  rw [ini_eq] at e; exact exq_sound hq g C _ (sat_init h) e
theorem nil {p : Par} : ∀ r ∈ ([] : List Req), Dead p r := fun _ h => by simp at h
theorem cons {p : Par} (q : Req) (qs : List Req) (h : Dead p q) (t : ∀ r ∈ qs, Dead p r) :
    ∀ r ∈ q :: qs, Dead p r := fun r m => by
  rcases List.mem_cons.mp m with rfl | m
  · exact h
  · exact t r m
#print axioms check
end
end D.L41
