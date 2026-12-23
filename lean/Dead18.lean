import Family41
import N18p000666_1
import N18p002466_0
import N18p002556_0
import N18p003366_0
import N18p003456_0
import N18p003555_0
import N18p004446_1
import N18p004455_1
import N18p022266_1
import N18p022356_1
import N18p022446_1
import N18p022455_1
import N18p023346_2
import N18p023355_2
import N18p023445_2
import N18p024444_4
import N18p033336_12
import N18p033345_13
import N18p033444_14
import N18p222246_21
import N18p222255_19
import N18p222336_24
import N18p222345_20
import N18p222444_13
import N18p223335_32
import N18p223344_20
import N18p233334_201
import N18p333333_5
namespace D.L41
set_option Elab.async false
theorem rows18 : rows 6 0 18 = [[0,0,0,6,6,6],
    [0,0,2,4,6,6],
    [0,0,2,5,5,6],
    [0,0,3,3,6,6],
    [0,0,3,4,5,6],
    [0,0,3,5,5,5],
    [0,0,4,4,4,6],
    [0,0,4,4,5,5],
    [0,2,2,2,6,6],
    [0,2,2,3,5,6],
    [0,2,2,4,4,6],
    [0,2,2,4,5,5],
    [0,2,3,3,4,6],
    [0,2,3,3,5,5],
    [0,2,3,4,4,5],
    [0,2,4,4,4,4],
    [0,3,3,3,3,6],
    [0,3,3,3,4,5],
    [0,3,3,4,4,4],
    [2,2,2,2,4,6],
    [2,2,2,2,5,5],
    [2,2,2,3,3,6],
    [2,2,2,3,4,5],
    [2,2,2,4,4,4],
    [2,2,3,3,3,5],
    [2,2,3,3,4,4],
    [2,3,3,3,3,4],
    [3,3,3,3,3,3]] := by decide +kernel
/-- every profile with 18 holes is impossible -/
theorem dead18 : ∀ K ∈ rows 6 0 18, Dead (par 18 41 K) (base (K.getD 0 0)) := by
  rw [rows18]
  intro K m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact S18p000666.n0
  · exact S18p002466.n0
  · exact S18p002556.n0
  · exact S18p003366.n0
  · exact S18p003456.n0
  · exact S18p003555.n0
  · exact S18p004446.n0
  · exact S18p004455.n0
  · exact S18p022266.n0
  · exact S18p022356.n0
  · exact S18p022446.n0
  · exact S18p022455.n0
  · exact S18p023346.n0
  · exact S18p023355.n0
  · exact S18p023445.n0
  · exact S18p024444.n0
  · exact S18p033336.n0
  · exact S18p033345.n0
  · exact S18p033444.n0
  · exact S18p222246.n0
  · exact S18p222255.n0
  · exact S18p222336.n0
  · exact S18p222345.n0
  · exact S18p222444.n0
  · exact S18p223335.n0
  · exact S18p223344.n0
  · exact S18p233334.n0
  · exact S18p333333.n0
#print axioms dead18
end D.L41
