import Goal

/- V02. Use one matrix F on AB x CD, and test M M* as well as M* M in
   their conventional order.  The scalar condition is 36 times Gram = I. -/
open scoped ComplexConjugate
namespace Audit42
noncomputable section
open Classical
abbrev Q := Fin 6 × Fin 6
abbrev Array4 := Q → Q → ℂ

def both (M : Array4) : Prop :=
  (∀ i j, 36 * (∑ k, M i k * conj (M j k)) = if i = j then 1 else 0) ∧
  (∀ i j, 36 * (∑ k, conj (M k i) * M k j) = if i = j then 1 else 0)
def AC (F : Array4) : Array4 := fun x y => F (x.1,y.1) (x.2,y.2)
def AD (F : Array4) : Array4 := fun x y => F (x.1,y.1) (y.2,x.2)
def perfect (F : Array4) := both F ∧ both (AC F) ∧ both (AD F)
def sizes : Set ℕ :=
  { n | ∃ F : Array4, perfect F ∧ (Finset.univ.filter
             (fun z : Q × Q => F z.1 z.2 ≠ 0)).card = n }

def row (M : Array4) : Prop :=
  ∀ i j, (∑ k, M i k * conj (M j k)) = if i = j then 1/36 else 0
theorem scale (i j : Q) (v : ℂ) :
   (36 * v = if i = j then 1 else 0) ↔ (v = if i = j then 1/36 else 0) := by
  by_cases h : i = j
  · simp only [if_pos h]
    rw [eq_div_iff (by norm_num : (36:ℂ) ≠ 0),mul_comm]
  · simp [h]
theorem order (M : Array4) :
    both M ↔ row M ∧ row (fun i j => M j i) := by
  unfold both row
  simp only [scale]
  constructor
  · intro h
    refine ⟨h.1,fun i j => ?_⟩
    simpa only [mul_comm,eq_comm (a:=j) (b:=i)] using h.2 j i
  · intro h
    refine ⟨h.1,fun i j => ?_⟩
    simpa only [mul_comm,eq_comm (a:=j) (b:=i)] using h.2 j i

theorem model (F : Array4) :
    perfect F ↔ D.AME (fun z => F z.1 z.2) := by
  rw [perfect,order,order,order]
  constructor
  · rintro ⟨⟨ab,cd⟩,⟨ac,bd⟩,ad,bc⟩
    apply D.trace_one
    intro k i j
    fin_cases k
    · exact ab i j
    · exact ac i j
    · exact ad i j
    · exact bc i j
    · exact bd i j
    · exact cd i j
  · intro h
    exact ⟨⟨h.2 0,h.2 5⟩,⟨h.2 1,h.2 4⟩,h.2 2,h.2 3⟩

theorem semantics : sizes = D.attainable := by
  ext n
  rw [D.reduction]
  constructor
  · rintro ⟨F,h,k⟩
    exact ⟨_,(model F).mp h,k⟩
  · rintro ⟨ψ,h,k⟩
    exact ⟨fun i j => ψ (i,j),(model _).mpr h,k⟩
#print axioms semantics
end
end Audit42

namespace Audit42
open scoped ComplexConjugate
theorem realUpper : ∃ ψ : D.State, D.AME ψ ∧ D.support ψ = 60 ∧ ∀ w, conj (ψ w) = ψ w := by
  refine ⟨D.witness, D.witness_AME, D.witness_support, ?_⟩
  intro w
  unfold D.witness D.raw D.valC D.scale
  split_ifs <;> simp
#print axioms realUpper
end Audit42
