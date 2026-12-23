import Family41
import N17p000566_0
import N17p002366_0
import N17p002456_0
import N17p002555_0
import N17p003356_0
import N17p003446_0
import N17p003455_0
import N17p004445_1
import N17p022256_1
import N17p022346_1
import N17p022355_1
import N17p022445_1
import N17p023336_2
import N17p023345_2
import N17p023444_2
import N17p033335_13
import N17p033344_12
import N17p222236_21
import N17p222245_19
import N17p222335_20
import N17p222344_13
import N17p223334_20
import N17p233333_7
namespace D.L41
set_option Elab.async false
theorem rows17 : rows 6 0 17 = [[0,0,0,5,6,6],
    [0,0,2,3,6,6],
    [0,0,2,4,5,6],
    [0,0,2,5,5,5],
    [0,0,3,3,5,6],
    [0,0,3,4,4,6],
    [0,0,3,4,5,5],
    [0,0,4,4,4,5],
    [0,2,2,2,5,6],
    [0,2,2,3,4,6],
    [0,2,2,3,5,5],
    [0,2,2,4,4,5],
    [0,2,3,3,3,6],
    [0,2,3,3,4,5],
    [0,2,3,4,4,4],
    [0,3,3,3,3,5],
    [0,3,3,3,4,4],
    [2,2,2,2,3,6],
    [2,2,2,2,4,5],
    [2,2,2,3,3,5],
    [2,2,2,3,4,4],
    [2,2,3,3,3,4],
    [2,3,3,3,3,3]] := by decide +kernel
/-- every profile with 17 holes is impossible -/
theorem dead17 : ∀ K ∈ rows 6 0 17, Dead (par 17 40 K) (base (K.getD 0 0)) := by
  rw [rows17]
  intro K m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact S17p000566.n0
  · exact S17p002366.n0
  · exact S17p002456.n0
  · exact S17p002555.n0
  · exact S17p003356.n0
  · exact S17p003446.n0
  · exact S17p003455.n0
  · exact S17p004445.n0
  · exact S17p022256.n0
  · exact S17p022346.n0
  · exact S17p022355.n0
  · exact S17p022445.n0
  · exact S17p023336.n0
  · exact S17p023345.n0
  · exact S17p023444.n0
  · exact S17p033335.n0
  · exact S17p033344.n0
  · exact S17p222236.n0
  · exact S17p222245.n0
  · exact S17p222335.n0
  · exact S17p222344.n0
  · exact S17p223334.n0
  · exact S17p233333.n0
#print axioms dead17
end D.L41
