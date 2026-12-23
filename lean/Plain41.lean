import Minimum60
open Finset
open scoped ComplexConjugate

/-! The final theorem once more, written without any definition of this project. -/
namespace D.Plain41
set_option Elab.async false
noncomputable section
open Classical

/-- A 6×6×6×6 complex array is an absolutely maximally entangled state of four parties: for each of the three ways
to split the parties in two pairs, both Gram matrices of the 36×36 matrix are 1/36 times the identity. -/
def IsAME (ψ : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℂ) : Prop :=
  (∀ a b a' b', ∑ c, ∑ d, ψ a b c d * conj (ψ a' b' c d) = if a = a' ∧ b = b' then 1/36 else 0) ∧
  (∀ c d c' d', ∑ a, ∑ b, ψ a b c d * conj (ψ a b c' d') = if c = c' ∧ d = d' then 1/36 else 0) ∧
  (∀ a c a' c', ∑ b, ∑ d, ψ a b c d * conj (ψ a' b c' d) = if a = a' ∧ c = c' then 1/36 else 0) ∧
  (∀ b d b' d', ∑ a, ∑ c, ψ a b c d * conj (ψ a b' c d') = if b = b' ∧ d = d' then 1/36 else 0) ∧
  (∀ a d a' d', ∑ b, ∑ c, ψ a b c d * conj (ψ a' b c d') = if a = a' ∧ d = d' then 1/36 else 0) ∧
  (∀ b c b' c', ∑ a, ∑ d, ψ a b c d * conj (ψ a b' c' d) = if b = b' ∧ c = c' then 1/36 else 0)

/-- number of nonzero entries -/
def nonzeros (ψ : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℂ) : ℕ :=
  (univ.filter fun w : (Fin 6 × Fin 6) × (Fin 6 × Fin 6) => ψ w.1.1 w.1.2 w.2.1 w.2.2 ≠ 0).card

theorem isAME_iff (ψ : State) : AME ψ ↔ IsAME fun a b c d => ψ ((a,b),(c,d)) := by
  constructor
  · intro h
    refine ⟨fun a b a' b' => ?_,fun a b a' b' => ?_,fun a b a' b' => ?_,fun a b a' b' => ?_,fun a b a' b' => ?_,
      fun a b a' b' => ?_⟩
    · have e := h.2 0 (a,b) (a',b')
      unfold gram at e; rw [Fintype.sum_prod_type] at e; simp only [Prod.mk.injEq] at e; exact e
    · have e := h.2 5 (a,b) (a',b')
      unfold gram at e; rw [Fintype.sum_prod_type] at e; simp only [Prod.mk.injEq] at e; exact e
    · have e := h.2 1 (a,b) (a',b')
      unfold gram at e; rw [Fintype.sum_prod_type] at e; simp only [Prod.mk.injEq] at e; exact e
    · have e := h.2 4 (a,b) (a',b')
      unfold gram at e; rw [Fintype.sum_prod_type] at e; simp only [Prod.mk.injEq] at e; exact e
    · have e := h.2 2 (a,b) (a',b')
      unfold gram at e; rw [Fintype.sum_prod_type] at e; simp only [Prod.mk.injEq] at e; exact e
    · have e := h.2 3 (a,b) (a',b')
      unfold gram at e; rw [Fintype.sum_prod_type] at e; simp only [Prod.mk.injEq] at e; exact e
  · rintro ⟨h0,h5,h1,h4,h2,h3⟩
    refine trace_one ψ fun k r s => ?_
    rcases r with ⟨a,b⟩; rcases s with ⟨a',b'⟩
    unfold gram; rw [Fintype.sum_prod_type]; simp only [Prod.mk.injEq]
    fin_cases k
    · exact h0 a b a' b'
    · exact h1 a b a' b'
    · exact h2 a b a' b'
    · exact h3 a b a' b'
    · exact h4 a b a' b'
    · exact h5 a b a' b'

/-- Among all complex AME(4,6) states the least number of nonzero entries is exactly 60. -/
theorem minimum60_plain : IsLeast {n | ∃ ψ, IsAME ψ ∧ nonzeros ψ = n} 60 := by
  constructor
  · obtain ⟨ψ,h,e⟩ := (reduction 60).mp minimum60.1
    refine ⟨_,(isAME_iff ψ).mp h,?_⟩
    rw [← e]; unfold nonzeros support; congr
  · rintro n ⟨ψ,h,rfl⟩
    let φ : State := fun w => ψ w.1.1 w.1.2 w.2.1 w.2.2
    have t := minimum_iff_lower.mp minimum60 φ ((isAME_iff φ).mpr h)
    refine t.trans (le_of_eq ?_)
    unfold nonzeros support; congr
#check @minimum60_plain
#print axioms minimum60_plain
end
end D.Plain41
