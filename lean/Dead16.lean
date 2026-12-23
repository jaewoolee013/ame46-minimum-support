import Family41
import N16p000466_0
import N16p000556_0
import N16p002266_0
import N16p002356_0
import N16p002446_0
import N16p002455_0
import N16p003346_0
import N16p003355_0
import N16p003445_0
import N16p004444_1
import N16p022246_1
import N16p022255_1
import N16p022336_1
import N16p022345_1
import N16p022444_1
import N16p023335_2
import N16p023344_2
import N16p033334_13
import N16p222226_21
import N16p222235_19
import N16p222244_13
import N16p222334_13
import N16p223333_5
namespace D.L41
set_option Elab.async false
theorem rows16 : rows 6 0 16 = [[0,0,0,4,6,6],
    [0,0,0,5,5,6],
    [0,0,2,2,6,6],
    [0,0,2,3,5,6],
    [0,0,2,4,4,6],
    [0,0,2,4,5,5],
    [0,0,3,3,4,6],
    [0,0,3,3,5,5],
    [0,0,3,4,4,5],
    [0,0,4,4,4,4],
    [0,2,2,2,4,6],
    [0,2,2,2,5,5],
    [0,2,2,3,3,6],
    [0,2,2,3,4,5],
    [0,2,2,4,4,4],
    [0,2,3,3,3,5],
    [0,2,3,3,4,4],
    [0,3,3,3,3,4],
    [2,2,2,2,2,6],
    [2,2,2,2,3,5],
    [2,2,2,2,4,4],
    [2,2,2,3,3,4],
    [2,2,3,3,3,3]] := by decide +kernel
/-- every profile with 16 holes is impossible -/
theorem dead16 : ∀ K ∈ rows 6 0 16, Dead (par 16 39 K) (base (K.getD 0 0)) := by
  rw [rows16]
  intro K m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact S16p000466.n0
  · exact S16p000556.n0
  · exact S16p002266.n0
  · exact S16p002356.n0
  · exact S16p002446.n0
  · exact S16p002455.n0
  · exact S16p003346.n0
  · exact S16p003355.n0
  · exact S16p003445.n0
  · exact S16p004444.n0
  · exact S16p022246.n0
  · exact S16p022255.n0
  · exact S16p022336.n0
  · exact S16p022345.n0
  · exact S16p022444.n0
  · exact S16p023335.n0
  · exact S16p023344.n0
  · exact S16p033334.n0
  · exact S16p222226.n0
  · exact S16p222235.n0
  · exact S16p222244.n0
  · exact S16p222334.n0
  · exact S16p223333.n0
#print axioms dead16
end D.L41
