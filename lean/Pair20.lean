import Family41
import N20d0_16
import N20d2_5
import N20d3_3
namespace D.L41
/-- no minimal state has 20 holes and no excess -/
theorem pair20x0 : D.Interface39.excludes 20 0 := by
  refine excludeSlim (by decide) fun d m l => ?_
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl
  · exact S20d0.n0
  · exact S20d2.n0
  · exact S20d3.n0
#print axioms pair20x0
end D.L41
