import Act41
import Levels
open Finset
open scoped ComplexConjugate
namespace D.L41
set_option Elab.async false
noncomputable section
open Classical
variable {ψ : State} {k : I} {r s a b : P} {w v : W}

theorem mass_nz : D.mass ψ w ≠ 0 ↔ ψ w ≠ 0 := not_congr Complex.normSq_eq_zero

/-- orthogonal rows that share a column share a second one -/
theorem share (h : AME ψ) (k : I) (r s c : P) (ne : r ≠ s) (hr : ψ (slot k r c) ≠ 0)
    (hs : ψ (slot k s c) ≠ 0) : ∃ d, d ≠ c ∧ ψ (slot k r d) ≠ 0 ∧ ψ (slot k s d) ≠ 0 := by
  by_contra! t
  have o := h.2 k r s
  rw [if_neg ne] at o
  unfold gram at o
  rw [sum_eq_single c] at o
  · rcases mul_eq_zero.mp o with e | e
    · exact hr e
    · exact hs ((map_eq_zero _).mp e)
  · intro d _ nd
    by_cases z : ψ (slot k r d) = 0
    · rw [z,zero_mul]
    · rw [t d nd z,map_zero,mul_zero]
  · intro n; exact (n (mem_univ _)).elim

/-- the configuration of true masses -/
def conf (ψ : State) (h : AME ψ) : Conf where
  m w := 36 * D.mass ψ w
  nn w := mul_nonneg (by norm_num) (Complex.normSq_nonneg _)
  unit k r := by rw [← mul_sum,mass_sum h]; norm_num
  meet k r s c ne hr hs := by
    have z (w : W) : 36 * D.mass ψ w ≠ 0 ↔ ψ w ≠ 0 := by
      rw [← mass_nz]; simp
    simp only [z] at hr hs ⊢
    exact share h k r s c ne hr hs

variable {h : AME ψ}
theorem conf_nz : (conf ψ h).m w ≠ 0 ↔ ψ w ≠ 0 := by
  show 36 * D.mass ψ w ≠ 0 ↔ _
  rw [← mass_nz]; simp
theorem conf_full : (conf ψ h).full w ↔ D.full ψ w := by
  show 36 * D.mass ψ w = 1 ↔ D.mass ψ w = 1/36
  constructor <;> intro e <;> linarith
theorem conf_res : (conf ψ h).res w ↔ ψ w ≠ 0 ∧ ¬ D.full ψ w :=
  and_congr conf_nz (not_congr conf_full)

/-- support facts shared by every configuration that is read off a state -/
structure Reads (ψ : State) (c : Conf) : Prop where
  nz : ∀ w, c.m w ≠ 0 ↔ ψ w ≠ 0
  full : ∀ w, c.full w ↔ D.full ψ w
theorem conf_reads (h : AME ψ) : Reads ψ (conf ψ h) := ⟨fun _ => conf_nz,fun _ => conf_full⟩
variable {c : Conf}
theorem Reads.res (g : Reads ψ c) (w : W) : c.res w ↔ ψ w ≠ 0 ∧ ¬ D.full ψ w :=
  and_congr (g.nz w) (not_congr (g.full w))
theorem Reads.nf (g : Reads ψ c) (h : AME ψ) : (univ.filter fun w => c.full w).card + q ψ = 36 := by
  have e : (univ.filter fun w => c.full w).card = numFull ψ := by
    unfold numFull; congr 1; ext w; simp only [mem_filter,g.full]
  have := (counts h 0).1
  unfold q; omega
theorem Reads.nr (g : Reads ψ c) : (univ.filter fun w => c.res w).card = residual ψ := by
  unfold residual; congr 1; ext w; simp only [mem_filter,g.res]

def axis : Fin 4 → Axis
  | 0 => .a
  | 1 => .b
  | 2 => .c
  | 3 => .d
theorem rd_write (i j : Fin 4) (w : W) (x : I) :
    rd j (writeAt (axis i) w x) = if j = i then x else rd j w := by
  fin_cases i <;> fin_cases j <;> rfl
theorem Reads.tw (g : Reads ψ c) (h : AME ψ) (least : ∀ φ, AME φ → support ψ ≤ support φ)
    (i : Fin 4) (x y : I) (ne : x ≠ y) : ∃ w v, rd i w = x ∧ rd i v = y ∧ (∀ j, j ≠ i → rd j w = rd j v) ∧
      ((c.m w ≠ 0 ∧ c.m v = 0) ∨ (c.m w = 0 ∧ c.m v ≠ 0)) := by
  have d := distinct_levels h least (axis i) ne
  have : ∃ w : W, ¬ (ψ (writeAt (axis i) w x) ≠ 0 ↔ ψ (writeAt (axis i) w y) ≠ 0) := by
    by_contra! t; exact d (Set.ext t)
  obtain ⟨w,hw⟩ := this
  refine ⟨writeAt (axis i) w x,writeAt (axis i) w y,?_,?_,?_,?_⟩
  · rw [rd_write,if_pos rfl]
  · rw [rd_write,if_pos rfl]
  · intro j nj; rw [rd_write,rd_write,if_neg nj,if_neg nj]
  · rw [← g.nz,← g.nz] at hw
    by_cases e : c.m (writeAt (axis i) w x) = 0
    · refine .inr ⟨e,fun f => hw ⟨fun t => (t e).elim,fun t => (t f).elim⟩⟩
    · refine .inl ⟨e,by_contra fun f => hw ⟨fun _ => f,fun _ => e⟩⟩

/-! ### Counting holes of a symbol -/
theorem ax_cover : ∀ i : Fin 4, ∃ k e, ax k e = i := by decide
theorem ax_pair : ∀ i j : Fin 4, j ≠ i → ∃ k e, ax k e = i ∧ ax k (!e) = j := by decide
theorem fc_le (c : Conf) (i : Fin 4) (x : I) : fc c i x ≤ 6 := by
  obtain ⟨k,e,rfl⟩ := ax_cover i
  rw [← open_count]
  exact (card_le_univ _).trans (by simp [I])
/-- no symbol has exactly one hole -/
theorem fc_ne5 (c : Conf) (i : Fin 4) (x : I) : fc c i x ≠ 5 := by
  intro five
  have one (k : I) (e : Bool) (hk : ax k e = i) (y y' : I) (hy : c.hole k (sp e x y))
      (hy' : c.hole k (sp e x y')) : y = y' := by
    have t : (univ.filter fun y => c.hole k (sp e x y)).card = 1 := by
      have a := open_count c k e x
      rw [hk,five] at a
      have b := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset I)) (fun y => c.hole k (sp e x y))
      rw [a] at b
      have : (univ : Finset I).card = 6 := by simp [I]
      omega
    exact card_le_one.mp t.le y (mem_filter.mpr ⟨mem_univ _,hy⟩) y' (mem_filter.mpr ⟨mem_univ _,hy'⟩)
  have same (w v : W) (hw : c.res w) (hv : c.res v) (ew : rd i w = x) (ev : rd i v = x) : w = v := by
    refine rd_ext fun j => ?_
    by_cases ij : j = i
    · rw [ij,ew,ev]
    obtain ⟨k,e,h1,h2⟩ := ax_pair i j ij
    have a := Conf.hole_pr hw k; have b := Conf.hole_pr hv k
    rw [pr_sp k e,h1,h2,ew] at a; rw [pr_sp k e,h1,h2,ev] at b
    exact one k e h1 _ _ a b
  obtain ⟨k,e,hk⟩ := ax_cover i
  have : ∃ y, c.hole k (sp e x y) := by
    by_contra t
    have t : ∀ y, ¬ c.hole k (sp e x y) := fun y m => t ⟨y,m⟩
    have a := open_count c k e x
    rw [hk,five,filter_true_of_mem fun y _ => t y] at a
    simp [I] at a
  obtain ⟨y,hy⟩ := this
  obtain ⟨a,b,ne,ha,hb⟩ := two_res hy
  have z (d : P) : rd i (slot k (sp e x y) d) = x := by
    have := pr_slot k (sp e x y) d
    rw [pr_sp k e] at this
    rw [← hk]; exact (sp_inj this).1
  exact ne (slot_inj (same _ _ ha hb (z a) (z b))).2
theorem fc_act (c : Conf) (i : Fin 4) (x : I) : fc c i x = 6 ∨ fc c i x + 2 ≤ 6 := by
  have := fc_le c i x; have := fc_ne5 c i x; omega
theorem fc_sum (c : Conf) (i : Fin 4) : ∑ x, fc c i x = (univ.filter fun w => c.full w).card := by
  rw [card_eq_sum_card_fiberwise (f := rd i) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun x _ => ?_
  unfold fc; rw [filter_filter]
#print axioms fc_ne5
#print axioms Reads.tw
end
end D.L41
