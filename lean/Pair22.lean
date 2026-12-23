import Family41
import N22d0_11
import N22d2_6
import N22d3_2
namespace D.L41
/-- no minimal state has 22 holes and no excess -/
theorem pair22x0 : D.Interface39.excludes 22 0 := by
  refine excludeSlim (by decide) fun d m l => ?_
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl
  · exact S22d0.n0
  · exact S22d2.n0
  · exact S22d3.n0
#check @pair22x0
#print axioms pair22x0
end D.L41
