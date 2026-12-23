import Family41
import N15p000366_0
import N15p000456_0
import N15p000555_0
import N15p002256_0
import N15p002346_0
import N15p002355_0
import N15p002445_0
import N15p003336_0
import N15p003345_0
import N15p003444_0
import N15p022236_1
import N15p022245_1
import N15p022335_1
import N15p022344_1
import N15p023334_2
import N15p033333_12
import N15p222225_19
import N15p222234_13
import N15p222333_5
namespace D.L41
set_option Elab.async false
theorem rows15 : rows 6 0 15 = [[0,0,0,3,6,6],
    [0,0,0,4,5,6],
    [0,0,0,5,5,5],
    [0,0,2,2,5,6],
    [0,0,2,3,4,6],
    [0,0,2,3,5,5],
    [0,0,2,4,4,5],
    [0,0,3,3,3,6],
    [0,0,3,3,4,5],
    [0,0,3,4,4,4],
    [0,2,2,2,3,6],
    [0,2,2,2,4,5],
    [0,2,2,3,3,5],
    [0,2,2,3,4,4],
    [0,2,3,3,3,4],
    [0,3,3,3,3,3],
    [2,2,2,2,2,5],
    [2,2,2,2,3,4],
    [2,2,2,3,3,3]] := by decide +kernel
/-- every profile with 15 holes is impossible -/
theorem dead15 : ∀ K ∈ rows 6 0 15, Dead (par 15 38 K) (base (K.getD 0 0)) := by
  rw [rows15]
  intro K m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact S15p000366.n0
  · exact S15p000456.n0
  · exact S15p000555.n0
  · exact S15p002256.n0
  · exact S15p002346.n0
  · exact S15p002355.n0
  · exact S15p002445.n0
  · exact S15p003336.n0
  · exact S15p003345.n0
  · exact S15p003444.n0
  · exact S15p022236.n0
  · exact S15p022245.n0
  · exact S15p022335.n0
  · exact S15p022344.n0
  · exact S15p023334.n0
  · exact S15p033333.n0
  · exact S15p222225.n0
  · exact S15p222234.n0
  · exact S15p222333.n0
#print axioms dead15
end D.L41
