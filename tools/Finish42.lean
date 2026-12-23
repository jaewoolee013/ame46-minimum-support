import External42
import Plain41
theorem Audit42.exact60 : IsLeast Audit42.sizes 60 := Audit42.semantics.symm ▸ D.minimum60
theorem Audit42.no59 : 59 ∉ Audit42.sizes := by
  intro h
  have h' : 60 ≤ 59 := Audit42.exact60.2 h
  omega
#check @D.minimum60
#check @D.Plain41.minimum60_plain
#check @Audit42.exact60
#print axioms D.attains60
#print axioms D.R23.listed
#print axioms D.L41.check
#print axioms D.minimum60
#print axioms D.Plain41.minimum60_plain
#print axioms D.eight41
#print axioms Audit42.exact60
#print axioms Audit42.no59
theorem Audit42.lowerAll (ψ : D.State) (u : D.Bases) (h : D.AME ψ) :
    60 ≤ D.support (D.coords u ψ) :=
  D.minimum60.2 (show D.support (D.coords u ψ) ∈ D.attainable from ⟨ψ,u,h,rfl⟩)
#print axioms Audit42.lowerAll
