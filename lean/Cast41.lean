import Lane41
open Finset
namespace D.L41
set_option Elab.async false

theorem ro_zero (k : I) : ro k.val (idx (0,0)) = 0 := by rw [ro_pair]; simp
theorem co_pos (k : I) (c : P) : co k.val (idx c) = pos (slot k (0,0) c) := by
  rw [pos_slot,ro_zero,Nat.zero_add]
theorem co_op (k : I) (c : P) : co (op k).val (idx c) = ro k.val (idx c) := by
  unfold co op; congr 1; show 5 - (5 - k.val) = _; omega
theorem op_op (k : I) : op (op k) = k := by unfold op; apply Fin.ext; show 5 - (5 - k.val) = _; omega
theorem sum_slot {M : Type*} [AddCommMonoid M] (k : I) (f : W → M) :
    ∑ w, f w = ∑ r : P, ∑ c : P, f (slot k r c) := by
  rw [← (cutEquiv k).sum_comp f,Fintype.sum_prod_type]; rfl

theorem cp_lan (k : I) : cp k.val = lan fun w => if pr k w = (0,0) then 1 else 0 := by
  rw [lan_sum,sum_slot k,sum_eq_single (0,0),cp_sum]
  · refine sum_congr rfl fun c _ => ?_
    simp [pr_slot,co_pos]
  · intro r _ ne; simp only [pr_slot,if_neg ne,zero_mul,sum_const_zero]
  · simp

theorem row_sum (k : I) (N : Nat) :
    N &&& cp k.val = ∑ c : P, (N.testBit (co k.val (idx c))).toNat * 2 ^ co k.val (idx c) := by
  have lt : ∀ w, (if pr k w = (0,0) then 1 else 0) < 4096 := fun w => by split <;> omega
  have g : N &&& cp k.val = lan fun w => if pr k w = (0,0) then (N.testBit (pos w)).toNat else 0 := by
    have e : cp k.val = ones &&& cp k.val := by
      rw [ones_lan,cp_lan]; symm
      exact lan_mask (fun _ => by omega) lt lt fun w => by split <;> rfl
    rw [e,← Nat.and_assoc,pick,cp_lan]
    refine lan_mask (fun w => ?_) lt (fun w => ?_) fun w => ?_
    · exact lt_of_le_of_lt (Bool.toNat_le _) (by omega)
    · split
      · exact lt_of_le_of_lt (Bool.toNat_le _) (by omega)
      · omega
    · cases N.testBit (pos w) <;> split <;> rfl
  rw [g,lan_sum,sum_slot k,sum_eq_single (0,0)]
  · refine sum_congr rfl fun c _ => ?_
    simp [pr_slot,co_pos]
  · intro r _ ne; simp only [pr_slot,if_neg ne,zero_mul,sum_const_zero]
  · simp

/-- copy one row pattern to every row -/
theorem cast_lan (k : I) (N : Nat) :
    (N &&& cp k.val) * cp (op k).val = lan fun w => (N.testBit (co k.val (idx (pr (op k) w)))).toNat := by
  rw [row_sum,cp_sum (op k),lan_sum,sum_slot k,sum_mul_sum,sum_comm]
  refine sum_congr rfl fun r _ => sum_congr rfl fun c _ => ?_
  have e : pr (op k) (slot k r c) = c := by rw [← flip k r c,pr_slot]
  rw [e,co_op,pos_slot,Nat.pow_add]; ring

theorem cast_tb (k : I) (r s c : P) (X : Nat) :
    ((rowOf k.val (idx r) X) * cp (op k).val).testBit (pos (slot k s c)) =
      X.testBit (pos (slot k r c)) := by
  have e : pr (op k) (slot k s c) = c := by rw [← flip k s c,pr_slot]
  show (((Nat.shiftRight X (ro k.val (idx r))) &&& cp k.val) * cp (op k).val).testBit _ = _
  rw [cast_lan,lan_pos (fun w => lt_of_le_of_lt (Bool.toNat_le _) (by omega)),e,shr_tb,← pos_slot]
  cases X.testBit (pos (slot k r c)) <;> rfl
#print axioms cast_tb
end D.L41
