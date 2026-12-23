import Close41
import Dead15
import Dead16
import Dead17
import Dead18
import Pair20
import Pair22

/-- The least support of a general complex AME(4,6) state, over all local bases, is 60. -/
theorem D.minimum60 : IsLeast D.attainable 60 :=
  D.L41.close41 D.L41.dead15 D.L41.dead16 D.L41.dead17 D.L41.dead18 D.L41.pair20x0 D.L41.pair22x0

/-- the eight pairs of the former remaining goal -/
theorem D.eight41 : D.Interface39.eight := by
  have t := D.minimum_iff_lower.mp D.minimum60
  have go (n e : ℕ) : D.Interface39.excludes n e := fun ψ h _ _ => by
    have a := t ψ h.1; have b := h.2.1; omega
  exact ⟨go _ _,go _ _,go _ _,go _ _,go _ _,go _ _,go _ _,go _ _⟩
#check @D.minimum60
#print axioms D.minimum60
