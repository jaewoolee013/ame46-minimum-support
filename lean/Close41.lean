import Family41
import Seal23
namespace D.L41
/-- the lower bound follows once every listed pair is excluded -/
theorem close41
    (h15 : ∀ K ∈ rows 6 0 15, Dead (par 15 38 K) (base (K.getD 0 0)))
    (h16 : ∀ K ∈ rows 6 0 16, Dead (par 16 39 K) (base (K.getD 0 0)))
    (h17 : ∀ K ∈ rows 6 0 17, Dead (par 17 40 K) (base (K.getD 0 0)))
    (h18 : ∀ K ∈ rows 6 0 18, Dead (par 18 41 K) (base (K.getD 0 0)))
    (h20 : D.Interface39.excludes 20 0) (h22 : D.Interface39.excludes 22 0) : IsLeast D.attainable 60 := by
  rw [D.minimum_iff_lower]
  by_contra bad
  obtain ⟨ψ,h,small,least,_⟩ := D.minimal bad
  have c : D.Interface39.minimumCase ψ := ⟨h,small,least⟩
  have t := D.R23.listed (ψ := ψ) c
  simp only [D.R23.table,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at t
  rcases t with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · exact exclude (by decide) (by decide) h15 ψ c a b
  · exact exclude (by decide) (by decide) h15 ψ c a b
  · exact exclude (by decide) (by decide) h15 ψ c a b
  · exact exclude (by decide) (by decide) h16 ψ c a b
  · exact exclude (by decide) (by decide) h16 ψ c a b
  · exact exclude (by decide) (by decide) h16 ψ c a b
  · exact exclude (by decide) (by decide) h16 ψ c a b
  · exact exclude (by decide) (by decide) h17 ψ c a b
  · exact exclude (by decide) (by decide) h18 ψ c a b
  · exact exclude (by decide) (by decide) h18 ψ c a b
  · exact h20 ψ c a b
  · exact h22 ψ c a b
#print axioms close41
end D.L41
