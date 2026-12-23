import Step41
open Finset
namespace D.L41
set_option Elab.async false
noncomputable section
open Classical
variable {p : Par} {c : Conf} {s : St} {k : I} {r t a b x y : P} {w v : W}

/-- word number at row `r`, column `a` of cut `t` -/
def wn (t r a : Nat) : Nat := Nat.div (Nat.add (ro t r) (co t a)) 12
theorem wn_eq (k : I) (r a : P) : wn k.val (idx r) (idx a) = ix (slot k r a) := by
  show (ro k.val (idx r) + co k.val (idx a)) / 12 = _
  rw [← pos_slot]; unfold pos; omega
def at' (X t r a : Nat) : Bool := tb X (Nat.add (ro t r) (co t a))
theorem at_eq {X : Nat} : at' X k.val (idx r) (idx a) = X.testBit (pos (slot k r a)) := by
  rw [at',tb_eq,pos_slot]; rfl

theorem in_row {S X : Nat} (h : incl (rowOf k.val (idx r) X) S = true)
    (g : X.testBit (pos (slot k r a)) = true) : S.testBit (co k.val (idx a)) = true :=
  incl_tb h (by rw [row_tb]; exact g)
theorem co_bit (h : (bit (co k.val (idx a))).testBit (co k.val (idx b)) = true) : a = b := by
  rw [bit_tb,decide_eq_true_eq] at h; exact co_inj h
theorem co_bits (h : (Nat.lor (bit (co k.val (idx a))) (bit (co k.val (idx b)))).testBit
    (co k.val (idx x)) = true) : x = a ∨ x = b := by
  rw [or_tb,Bool.or_eq_true] at h
  exact h.imp (fun h => (co_bit h).symm) (fun h => (co_bit h).symm)

theorem hole_of (h : ¬ ∃ d, c.full (slot k r d)) : c.hole k r := fun d f => h ⟨d,f⟩
theorem two_res (h : c.hole k r) : ∃ a b, a ≠ b ∧ c.res (slot k r a) ∧ c.res (slot k r b) := by
  obtain ⟨a,_,g⟩ := Conf.hole_other h (0,0)
  obtain ⟨b,n,f⟩ := Conf.hole_other h a
  exact ⟨a,b,n.symm,g,f⟩

/-- no full candidate left in a row -/
def r0 (t r : Nat) (s : St) : St := if Nat.beq (rowOf t r s.B) 0 then setR t r s else s
theorem s0 (h : Sat c s) : Sat c (r0 k.val (idx r) s) := by
  unfold r0; split
  next e =>
    refine sat_setR h (hole_of ?_)
    rintro ⟨d,f⟩
    have m := h.b _ f
    rw [← row_tb,zero_tb e] at m; exact Bool.noConfusion m
  next => exact h
/-- at most one residual candidate left in a row -/
def r1 (t r a : Nat) (s : St) : St := if incl (rowOf t r s.A) (bit (co t a)) then setU t r s else s
theorem s1 (h : Sat c s) : Sat c (r1 k.val (idx r) (idx a) s) := by
  unfold r1; split
  next e =>
    refine sat_setU h fun z => ?_
    obtain ⟨x,y,n,f,g⟩ := two_res z
    exact n ((co_bit (in_row e (h.a _ f))).symm.trans (co_bit (in_row e (h.a _ g))))
  next => exact h
/-- the only full candidate in a row that has a full word -/
def r2 (t r a : Nat) (s : St) : St :=
  if tb s.U (pb t r) && incl (rowOf t r s.B) (bit (co t a)) then learnF (wn t r a) s else s
theorem s2 (h : Sat c s) : Sat c (r2 k.val (idx r) (idx a) s) := by
  unfold r2; split
  next e =>
    rw [Bool.and_eq_true,tb_eq] at e
    rw [wn_eq]; apply sat_learnF h
    by_contra n
    refine h.u _ _ e.1 (hole_of ?_)
    rintro ⟨d,f⟩
    have := co_bit (in_row e.2 (h.b _ f)); subst this; exact n f
  next => exact h
/-- the only two residual candidates in a row of holes -/
def r3 (t r a b : Nat) (s : St) : St :=
  if tb s.R (pb t r) && incl (rowOf t r s.A) (Nat.lor (bit (co t a)) (bit (co t b)))
  then learnD (wn t r a) (learnD (wn t r b) s) else s
theorem s3 (h : Sat c s) : Sat c (r3 k.val (idx r) (idx a) (idx b) s) := by
  unfold r3; split
  next e =>
    rw [Bool.and_eq_true,tb_eq] at e
    obtain ⟨x,y,n,f,g⟩ := two_res (h.r _ _ e.1)
    have u := co_bits (in_row e.2 (h.a _ f)); have v := co_bits (in_row e.2 (h.a _ g))
    rw [wn_eq,wn_eq]
    have : c.res (slot k r a) ∧ c.res (slot k r b) := by
      rcases u with rfl|rfl <;> rcases v with rfl|rfl
      · exact (n rfl).elim
      · exact ⟨f,g⟩
      · exact ⟨g,f⟩
      · exact (n rfl).elim
    exact sat_learnD (sat_learnD h this.2) this.1
  next => exact h

def dropA (n : Nat) (s : St) : St := { s with A := minus s.A (bit (12*n)) }
theorem sat_dropA (h : Sat c s) (g : ¬ c.res w) : Sat c (dropA (ix w) s) where
  a v f := by
    show (minus _ _).testBit _ = true
    rw [minus_tb,h.a v f]
    by_cases e : (bit (12*ix w)).testBit (pos v) = true
    · rw [← bit_pos e] at f; exact (g f).elim
    · simp only [Bool.not_eq_true] at e; rw [e]; rfl
  b := h.b
  d := h.d
  f := h.f
  r := h.r
  u := h.u
def dropB (n : Nat) (s : St) : St := { s with B := minus s.B (bit (12*n)) }
theorem sat_dropB (h : Sat c s) (g : ¬ c.full w) : Sat c (dropB (ix w) s) where
  b v f := by
    show (minus _ _).testBit _ = true
    rw [minus_tb,h.b v f]
    by_cases e : (bit (12*ix w)).testBit (pos v) = true
    · rw [← bit_pos e] at f; exact (g f).elim
    · simp only [Bool.not_eq_true] at e; rw [e]; rfl
  a := h.a
  d := h.d
  f := h.f
  r := h.r
  u := h.u

/-- a word that is a corner of no candidate rectangle -/
def r4 (t r a : Nat) (s : St) : St :=
  if (let z := Nat.land s.A (Nat.mul (rowOf t r s.A) (cp (Nat.sub 5 t)))
      let q := Nat.land z (Nat.mul (rowOf (Nat.sub 5 t) a s.A) (cp t))
      incl q (Nat.lor (rmask t r) (rmask (Nat.sub 5 t) a)))
  then dropA (wn t r a) s else s
theorem s4 (h : Sat c s) : Sat c (r4 k.val (idx r) (idx a) s) := by
  unfold r4; split
  next e =>
    rw [wn_eq]; apply sat_dropA h
    intro g
    obtain ⟨t,ne,g1,d,nd,g2,g3⟩ := Conf.rectangle g
    have m : (Nat.land (Nat.land s.A (Nat.mul (rowOf k.val (idx r) s.A) (cp (op k).val)))
        (Nat.mul (rowOf (op k).val (idx a) s.A) (cp k.val))).testBit (pos (slot k t d)) = true := by
      rw [and_tb,and_tb,h.a _ g3]
      have e1 := cast_tb k r t d s.A
      have e2 := cast_tb (op k) a d t s.A
      rw [op_op,flip,flip] at e2
      change (Nat.mul _ _).testBit _ = _ at e1; change (Nat.mul _ _).testBit _ = _ at e2
      rw [e1,e2,h.a _ g2,h.a _ g1]; rfl
    have z := incl_tb e m
    rw [or_tb,Bool.or_eq_true] at z
    rcases z with z | z
    · have := rmask_tb z; rw [pr_slot] at this; exact ne this
    · have := rmask_tb (k := op k) z; rw [← flip k t d,pr_slot] at this; exact nd this
  next => exact h

def meets (t r s' A S : Nat) : Bool := incl (Nat.land (rowOf t r A) (rowOf t s' A)) S
theorem in_meets {S : Nat} (h : Sat c s) (e : meets k.val (idx r) (idx t) s.A S = true)
    (f : c.res (slot k r x)) (g : c.res (slot k t x)) : S.testBit (co k.val (idx x)) = true := by
  refine incl_tb e ?_
  rw [and_tb,row_tb,row_tb,h.a _ f,h.a _ g]; rfl
/-- two rows may not meet in a single column -/
def r5 (t r s' a : Nat) (s : St) : St :=
  if at' s.D t r a && (!Nat.beq r s') && meets t r s' s.A (bit (co t a)) then dropA (wn t s' a) s else s
theorem s5 (h : Sat c s) : Sat c (r5 k.val (idx r) (idx t) (idx a) s) := by
  unfold r5; split
  next e =>
    rw [Bool.and_eq_true,Bool.and_eq_true,at_eq] at e
    have ne : r ≠ t := by
      rintro rfl; have := e.1.2; simp [Nat.beq_eq] at this
    rw [wn_eq]; apply sat_dropA h
    intro g
    obtain ⟨d,nd,f1,f2⟩ := Conf.pairing (h.d _ e.1.1) g ne
    exact nd (co_bit (in_meets h e.2 f1 f2)).symm
  next => exact h
def r6 (t r s' a b : Nat) (s : St) : St :=
  if at' s.D t r a && at' s.D t s' a && (!Nat.beq r s') &&
      meets t r s' s.A (Nat.lor (bit (co t a)) (bit (co t b)))
  then learnD (wn t r b) (learnD (wn t s' b) s) else s
theorem s6 (h : Sat c s) : Sat c (r6 k.val (idx r) (idx t) (idx a) (idx b) s) := by
  unfold r6; split
  next e =>
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,at_eq,at_eq] at e
    have ne : r ≠ t := by
      rintro rfl; have := e.1.2; simp [Nat.beq_eq] at this
    obtain ⟨d,nd,f1,f2⟩ := Conf.pairing (h.d _ e.1.1.1) (h.d _ e.1.1.2) ne
    have : d = b := (co_bits (in_meets h e.2 f1 f2)).resolve_left nd
    subst this
    rw [wn_eq,wn_eq]
    exact sat_learnD (sat_learnD h f2) f1
  next => exact h

def cutA (M : Nat) (s : St) : St := { s with A := minus s.A M }
theorem sat_cutA {M : Nat} (h : Sat c s) (g : ∀ w, c.res w → M.testBit (pos w) = false) :
    Sat c (cutA M s) where
  a w f := by
    show (minus _ _).testBit _ = true
    rw [minus_tb,h.a w f,g w f]; rfl
  b := h.b
  d := h.d
  f := h.f
  r := h.r
  u := h.u

theorem thin_two (g : Good p c) (th : p.thin = true) (ne : a ≠ b) (f1 : c.res (slot k r a))
    (f2 : c.res (slot k r b)) (f3 : c.res (slot k r x)) : x = a ∨ x = b := by
  by_contra! n
  have u := c.unit k r
  have le : ∑ d ∈ ({a,b,x} : Finset P), c.m (slot k r d) ≤ ∑ d, c.m (slot k r d) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => c.nn _
  rw [sum_insert (by simp [ne,n.1.symm]),sum_insert (by simp [n.2.symm]),sum_singleton,
    g.half th _ f1,g.half th _ f2,g.half th _ f3,u] at le
  norm_num at le
/-- with all masses one half a row holds two words -/
def r7 (thin : Bool) (t r a b : Nat) (s : St) : St :=
  if thin && at' s.D t r a && at' s.D t r b && (!Nat.beq a b)
  then cutA (minus (rmask t r) (Nat.lor (bit (12 * wn t r a)) (bit (12 * wn t r b)))) s else s
theorem s7 (g : Good p c) (h : Sat c s) : Sat c (r7 p.thin k.val (idx r) (idx a) (idx b) s) := by
  unfold r7; split
  next e =>
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,at_eq,at_eq] at e
    have ne : a ≠ b := by
      rintro rfl; have := e.2; simp [Nat.beq_eq] at this
    refine sat_cutA h fun w f => ?_
    rw [minus_tb,wn_eq,wn_eq]
    by_cases m : (rmask k.val (idx r)).testBit (pos w) = true
    · have pw := rmask_tb m
      have sw := slot_pr k w
      rw [pw] at sw
      have f' : c.res (slot k r (pr (op k) w)) := by rw [sw]; exact f
      have := thin_two g e.1.1.1 ne (h.d _ e.1.1.2) (h.d _ e.1.2) f'
      have hit : (Nat.lor (bit (12 * ix (slot k r a))) (bit (12 * ix (slot k r b)))).testBit (pos w) = true := by
        rw [or_tb,bit_tb,bit_tb,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq]
        rcases this with z | z
        · left; rw [z] at sw; rw [sw]; rfl
        · right; rw [z] at sw; rw [sw]; rfl
      rw [hit]; simp
    · simp only [Bool.not_eq_true] at m; rw [m]; rfl
  next => exact h
#print axioms s7
end
end D.L41
