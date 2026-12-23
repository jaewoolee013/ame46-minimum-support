import Excess
import Mathlib.Tactic.Linarith
open Finset
namespace D.L41
set_option Elab.async false
noncomputable section

/-- Abstract support data of a state: masses normalised to unit plane sums. -/
structure Conf where
  m : W → ℝ
  nn : ∀ w, 0 ≤ m w
  unit : ∀ (k : I) (r : P), ∑ c : P, m (slot k r c) = 1
  meet : ∀ (k : I) (r s c : P), r ≠ s → m (slot k r c) ≠ 0 → m (slot k s c) ≠ 0 →
    ∃ d, d ≠ c ∧ m (slot k r d) ≠ 0 ∧ m (slot k s d) ≠ 0

def op (k : I) : I := ⟨5 - k.val, by omega⟩
theorem flip (k : I) (r c : P) : slot (op k) c r = slot k r c := by fin_cases k <;> rfl
def pr (k : I) (w : W) : P := ((cutEquiv k).symm w).1
theorem pr_slot (k : I) (r c : P) : pr k (slot k r c) = r :=
  congrArg Prod.fst ((cutEquiv k).symm_apply_apply (r,c))
theorem slot_pr (k : I) (w : W) : slot k (pr k w) (pr (op k) w) = w := by
  obtain ⟨⟨r,c⟩,rfl⟩ := (cutEquiv k).surjective w
  change slot k (pr k (slot k r c)) (pr (op k) (slot k r c)) = slot k r c
  have e : pr (op k) (slot k r c) = c := by rw [← flip k r c,pr_slot]
  rw [pr_slot,e]
theorem slot_inj {k : I} {r c s d : P} (h : slot k r c = slot k s d) : r = s ∧ c = d := by
  have := (cutEquiv k).injective (a₁ := (r,c)) (a₂ := (s,d)) h
  exact ⟨congrArg Prod.fst this,congrArg Prod.snd this⟩

namespace Conf
variable (c : Conf)
def full (w : W) : Prop := c.m w = 1
def res (w : W) : Prop := c.m w ≠ 0 ∧ c.m w ≠ 1
def hole (k : I) (r : P) : Prop := ∀ d, ¬ c.full (slot k r d)
variable {c} {k : I} {r s a b : P} {w v : W}

theorem full_only (h : c.full (slot k r a)) (ne : b ≠ a) : c.m (slot k r b) = 0 := by
  have u := c.unit k r
  rw [← add_sum_erase _ _ (mem_univ a)] at u
  have h' : c.m (slot k r a) = 1 := h
  have z : ∑ x ∈ univ.erase a, c.m (slot k r x) = 0 := by linarith
  exact (sum_eq_zero_iff_of_nonneg (fun _ _ => c.nn _)).mp z b (mem_erase.mpr ⟨ne,mem_univ _⟩)

theorem full_nz (h : c.full w) : c.m w ≠ 0 := by
  have h' : c.m w = 1 := h
  rw [h']; norm_num

theorem res_hole (h : c.res (slot k r a)) : c.hole k r := by
  intro d f
  by_cases e : a = d
  · subst e; exact h.2 f
  · exact h.1 (full_only f e)

theorem hole_res (h : c.hole k r) (n : c.m (slot k r a) ≠ 0) : c.res (slot k r a) :=
  ⟨n,h a⟩

theorem hole_other (h : c.hole k r) (a : P) : ∃ d, d ≠ a ∧ c.res (slot k r d) := by
  by_contra! t
  have z : ∀ d, d ≠ a → c.m (slot k r d) = 0 := fun d n => by
    by_contra x; exact t d n (hole_res h x)
  have u := c.unit k r
  rw [sum_eq_single a (fun d _ n => z d n) (by simp)] at u
  exact h a u

/-- a residual cell shares another common residual cell with some other row -/
theorem rectangle (h : c.res (slot k r a)) :
    ∃ s, s ≠ r ∧ c.res (slot k s a) ∧ ∃ d, d ≠ a ∧ c.res (slot k r d) ∧ c.res (slot k s d) := by
  have hc : c.hole (op k) a := res_hole (a := r) (by rwa [flip])
  obtain ⟨s,ne,rs⟩ := hole_other hc r
  rw [flip] at rs
  obtain ⟨d,nd,x,y⟩ := c.meet k r s a ne.symm h.1 rs.1
  exact ⟨s,ne,rs,d,nd,hole_res (res_hole h) x,hole_res (res_hole rs) y⟩

theorem pairing (h : c.res (slot k r a)) (g : c.res (slot k s a)) (ne : r ≠ s) :
    ∃ d, d ≠ a ∧ c.res (slot k r d) ∧ c.res (slot k s d) := by
  obtain ⟨d,nd,x,y⟩ := c.meet k r s a ne h.1 g.1
  exact ⟨d,nd,hole_res (res_hole h) x,hole_res (res_hole g) y⟩
end Conf

open Classical in
/-- number of full words in the slice A = a -/
def Conf.fa (c : Conf) (a : I) : ℕ := (univ.filter fun w => c.full w ∧ w.1.1 = a).card
end
end D.L41
