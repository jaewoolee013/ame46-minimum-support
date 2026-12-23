import Cast41
open Finset
namespace D.L41
set_option Elab.async false
noncomputable section
open Classical

def rd (i : Fin 4) (w : W) : I :=
  match i with
  | 0 => w.1.1
  | 1 => w.1.2
  | 2 => w.2.1
  | 3 => w.2.2
/-- number of full words in a coordinate slice -/
def fc (c : Conf) (i : Fin 4) (x : I) : Nat := (univ.filter fun w => c.full w ∧ rd i w = x).card

structure Par where
  q : Nat
  X : Nat
  lo : Nat
  all : Bool
  thin : Bool
  K : List Nat
  hi : Nat

structure Good (p : Par) (c : Conf) : Prop where
  nf : (univ.filter fun w => c.full w).card + p.q = 36
  nr : (univ.filter fun w => c.res w).card ≤ p.X
  act : ∀ i x, fc c i x = 6 ∨ fc c i x + p.lo ≤ 6
  all : p.all = true → ∀ i x, fc c i x ≠ 6
  half : p.thin = true → ∀ w, c.res w → c.m w = 1/2
  tri : p.thin = true → ∀ (i : Fin 4) w v, c.res w → c.res v → (∀ j, j ≠ i → rd j w = rd j v) → w = v
  K : p.K ≠ [] → ∀ a : I, fc c 0 a + p.K.getD a.val 0 = 6
  hb : ∀ i x, 6 ≤ fc c i x + p.hi
  tw : ∀ (i : Fin 4) (x y : I), x ≠ y → ∃ w v, rd i w = x ∧ rd i v = y ∧ (∀ j, j ≠ i → rd j w = rd j v) ∧
    ((c.m w ≠ 0 ∧ c.m v = 0) ∨ (c.m w = 0 ∧ c.m v ≠ 0))

/-- candidate and settled information -/
structure St where
  A : Nat
  B : Nat
  D : Nat
  F : Nat
  R : Nat
  U : Nat

def pb (t r : Nat) : Nat := 36*t+r

structure Sat (c : Conf) (s : St) : Prop where
  a : ∀ w, c.res w → s.A.testBit (pos w) = true
  b : ∀ w, c.full w → s.B.testBit (pos w) = true
  d : ∀ w, s.D.testBit (pos w) = true → c.res w
  f : ∀ w, s.F.testBit (pos w) = true → c.full w
  r : ∀ k r, s.R.testBit (pb k.val (idx r)) = true → c.hole k r
  u : ∀ k r, s.U.testBit (pb k.val (idx r)) = true → ¬ c.hole k r

variable {p : Par} {c : Conf} {s : St} {k : I} {r t a b x y : P} {w v : W}

theorem pb_inj {k l : I} {r s : P} (h : pb k.val (idx r) = pb l.val (idx s)) : k = l ∧ r = s := by
  unfold pb at h
  have a := idx_lt r; have b := idx_lt s
  exact ⟨Fin.ext (by omega),idx_inj (by omega)⟩

namespace Conf
theorem not_hole_res (h : ¬ c.hole k r) : ¬ c.res (slot k r a) := fun g => h (res_hole g)
theorem full_not_hole (h : c.full (slot k r a)) : ¬ c.hole k r := fun g => g a h
theorem res_not_full (h : c.res w) : ¬ c.full w := h.2
theorem hole_pr (h : c.res w) (k : I) : c.hole k (pr k w) := by
  have := slot_pr k w; rw [← this] at h; exact res_hole h
theorem nohole_pr (h : c.full w) (k : I) : ¬ c.hole k (pr k w) := by
  have := slot_pr k w; rw [← this] at h; exact full_not_hole h
theorem full_uni (h : c.full (slot k r a)) (g : c.full (slot k r b)) : a = b := by
  by_contra ne; exact full_nz h (full_only g ne)
end Conf

def setR (t r : Nat) (s : St) : St :=
  { s with R := Nat.lor s.R (bit (pb t r)), B := minus s.B (rmask t r) }
def setU (t r : Nat) (s : St) : St :=
  { s with U := Nat.lor s.U (bit (pb t r)), A := minus s.A (rmask t r) }

theorem sat_setR (h : Sat c s) (g : c.hole k r) : Sat c (setR k.val (idx r) s) where
  a := h.a
  b w f := by
    show (minus _ _).testBit _ = true
    rw [minus_tb,h.b w f,rmask_ne]; rfl
    rintro rfl; exact Conf.nohole_pr f k g
  d := h.d
  f := h.f
  r l t m := by
    change (Nat.lor _ _).testBit _ = true at m
    rw [or_tb,bit_tb,Bool.or_eq_true,decide_eq_true_eq] at m
    rcases m with m | m
    · exact h.r l t m
    · obtain ⟨rfl,rfl⟩ := pb_inj m; exact g
  u := h.u
theorem sat_setU (h : Sat c s) (g : ¬ c.hole k r) : Sat c (setU k.val (idx r) s) where
  a w f := by
    show (minus _ _).testBit _ = true
    rw [minus_tb,h.a w f,rmask_ne]; rfl
    rintro rfl; exact g (Conf.hole_pr f k)
  b := h.b
  d := h.d
  f := h.f
  r := h.r
  u l t m := by
    change (Nat.lor _ _).testBit _ = true at m
    rw [or_tb,bit_tb,Bool.or_eq_true,decide_eq_true_eq] at m
    rcases m with m | m
    · exact h.u l t m
    · obtain ⟨rfl,rfl⟩ := pb_inj m; exact g

/-- row of word number `n` in cut `t` -/
def pin (t n : Nat) : Nat :=
  let a := Nat.div n 216; let b := Nat.mod (Nat.div n 36) 6
  let c := Nat.mod (Nat.div n 6) 6; let d := Nat.mod n 6
  match t with
  | 0 => 6*a+b
  | 1 => 6*a+c
  | 2 => 6*a+d
  | 3 => 6*b+c
  | 4 => 6*b+d
  | _ => 6*c+d
theorem pin_eq (k : I) (w : W) : pin k.val (ix w) = idx (pr k w) := by
  obtain ⟨⟨r,c⟩,rfl⟩ := (cutEquiv k).surjective w
  show pin k.val (ix (slot k r c)) = idx (pr k (slot k r c))
  rw [pr_slot]
  rcases r with ⟨r1,r2⟩; rcases c with ⟨c1,c2⟩
  have e (n m : Nat) : Nat.div n m = n / m := rfl
  have e' (n m : Nat) : Nat.mod n m = n % m := rfl
  fin_cases k <;> simp only [pin,ix,slot,idx,e,e'] <;> omega

def allR (n : Nat) (s : St) : St :=
  setR 0 (pin 0 n) (setR 1 (pin 1 n) (setR 2 (pin 2 n) (setR 3 (pin 3 n) (setR 4 (pin 4 n) (setR 5 (pin 5 n) s)))))
def allU (n : Nat) (s : St) : St :=
  setU 0 (pin 0 n) (setU 1 (pin 1 n) (setU 2 (pin 2 n) (setU 3 (pin 3 n) (setU 4 (pin 4 n) (setU 5 (pin 5 n) s)))))
theorem sat_allR (h : Sat c s) (g : c.res w) : Sat c (allR (ix w) s) := by
  have z (k : I) := Conf.hole_pr g k
  have e (k : I) := pin_eq k w
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4; have e5 := e 5
  change pin 0 _ = _ at e0; change pin 1 _ = _ at e1; change pin 2 _ = _ at e2
  change pin 3 _ = _ at e3; change pin 4 _ = _ at e4; change pin 5 _ = _ at e5
  unfold allR; rw [e0,e1,e2,e3,e4,e5]
  exact sat_setR (k := 0) (sat_setR (k := 1) (sat_setR (k := 2) (sat_setR (k := 3) (sat_setR (k := 4)
    (sat_setR (k := 5) h (z 5)) (z 4)) (z 3)) (z 2)) (z 1)) (z 0)
theorem sat_allU (h : Sat c s) (g : c.full w) : Sat c (allU (ix w) s) := by
  have z (k : I) := Conf.nohole_pr g k
  have e (k : I) := pin_eq k w
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4; have e5 := e 5
  change pin 0 _ = _ at e0; change pin 1 _ = _ at e1; change pin 2 _ = _ at e2
  change pin 3 _ = _ at e3; change pin 4 _ = _ at e4; change pin 5 _ = _ at e5
  unfold allU; rw [e0,e1,e2,e3,e4,e5]
  exact sat_setU (k := 0) (sat_setU (k := 1) (sat_setU (k := 2) (sat_setU (k := 3) (sat_setU (k := 4)
    (sat_setU (k := 5) h (z 5)) (z 4)) (z 3)) (z 2)) (z 1)) (z 0)

def clr (t r : Nat) (s : St) : St := { s with B := minus s.B (rmask t r) }
theorem sat_clr (h : Sat c s) (ng : ∀ w, c.full w → pr k w ≠ r) : Sat c (clr k.val (idx r) s) where
  a := h.a
  b w f := by
    show (minus _ _).testBit _ = true
    rw [minus_tb,h.b w f,rmask_ne (ng w f)]; rfl
  d := h.d
  f := h.f
  r := h.r
  u := h.u

/-- record a residual word -/
def learnD (n : Nat) (s : St) : St :=
  let s := allR n s
  { s with D := Nat.lor s.D (bit (12*n)) }
theorem bit_pos {w v : W} (h : (bit (12 * ix w)).testBit (pos v) = true) : w = v := by
  rw [bit_tb,decide_eq_true_eq] at h; exact pos_inj h
theorem sat_learnD (h : Sat c s) (g : c.res w) : Sat c (learnD (ix w) s) := by
  have z := sat_allR h g
  exact { z with
    d := fun v m => by
      change (Nat.lor _ _).testBit _ = true at m
      rw [or_tb,Bool.or_eq_true] at m
      rcases m with m | m
      · exact z.d v m
      · rw [← bit_pos m]; exact g }

/-- record a full word: all of its rows are emptied of other candidates -/
def wipe (n : Nat) (B : Nat) : Nat :=
  minus (minus (minus (minus (minus (minus B (rmask 0 (pin 0 n))) (rmask 1 (pin 1 n))) (rmask 2 (pin 2 n)))
    (rmask 3 (pin 3 n))) (rmask 4 (pin 4 n))) (rmask 5 (pin 5 n))
def learnF (n : Nat) (s : St) : St :=
  let s := allU n s
  { s with F := Nat.lor s.F (bit (12*n)), B := Nat.lor (wipe n s.B) (bit (12*n)) }
theorem wipe_tb {B : Nat} (h : B.testBit (pos v) = true) (d : ∀ k, pr k v ≠ pr k w) :
    (wipe (ix w) B).testBit (pos v) = true := by
  have e (k : I) := pin_eq k w
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4; have e5 := e 5
  change pin 0 _ = _ at e0; change pin 1 _ = _ at e1; change pin 2 _ = _ at e2
  change pin 3 _ = _ at e3; change pin 4 _ = _ at e4; change pin 5 _ = _ at e5
  unfold wipe; rw [e0,e1,e2,e3,e4,e5]
  have n (k : I) := rmask_ne (d k)
  have n0 := n 0; have n1 := n 1; have n2 := n 2; have n3 := n 3; have n4 := n 4; have n5 := n 5
  change (rmask 0 _).testBit _ = _ at n0; change (rmask 1 _).testBit _ = _ at n1
  change (rmask 2 _).testBit _ = _ at n2; change (rmask 3 _).testBit _ = _ at n3
  change (rmask 4 _).testBit _ = _ at n4; change (rmask 5 _).testBit _ = _ at n5
  simp only [minus_tb,h,n0,n1,n2,n3,n4,n5]; rfl
theorem full_apart (f : c.full w) (g : c.full v) (ne : v ≠ w) (k : I) : pr k v ≠ pr k w := by
  intro e
  have a := slot_pr k v; have b := slot_pr k w
  rw [e] at a
  have g' : c.full (slot k (pr k w) (pr (op k) v)) := by rw [a]; exact g
  have f' : c.full (slot k (pr k w) (pr (op k) w)) := by rw [b]; exact f
  have z := Conf.full_uni g' f'
  exact ne (a.symm.trans (by rw [z]; exact b))
theorem sat_learnF (h : Sat c s) (g : c.full w) : Sat c (learnF (ix w) s) := by
  have z := sat_allU h g
  exact { z with
    b := fun v f => by
      show (Nat.lor _ _).testBit _ = true
      rw [or_tb,Bool.or_eq_true]
      by_cases e : v = w
      · right; subst e; rw [bit_tb]; exact decide_eq_true rfl
      · left; exact wipe_tb (z.b v f) (full_apart g f e)
    f := fun v m => by
      change (Nat.lor _ _).testBit _ = true at m
      rw [or_tb,Bool.or_eq_true] at m
      rcases m with m | m
      · exact z.f v m
      · rw [← bit_pos m]; exact g }
#print axioms sat_learnF
end
end D.L41
