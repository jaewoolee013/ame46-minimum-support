import Sym41
open Finset
namespace D.L41
set_option Elab.async false
set_option maxRecDepth 20000

/-! Sum of all lanes, two residues at a time. -/
def big : Nat := 16777215
def me : Nat := 0xfff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff
def mo : Nat := 0xfff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000
def dsum (N : Nat) : Nat :=
  Nat.add (Nat.mod (Nat.land N me) big) (Nat.mod (Nat.div (Nat.land N mo) 4096) big)
theorem me_lan : me = lan fun w => if ix w % 2 = 0 then 4095 else 0 := by
  rw [lan_sum]; decide +kernel
theorem mo_lan : mo = lan fun w => if ix w % 2 = 0 then 0 else 4095 := by
  rw [lan_sum]; decide +kernel
theorem pow_big (j : Nat) : 2^(24*j) ≡ 1 [MOD big] := by
  rw [Nat.pow_mul]
  have : (2^24) ≡ 1 [MOD big] := by decide
  simpa using this.pow j
theorem and_4095 {a : Nat} (h : a < 4096) : a &&& 4095 = a := by
  have := Nat.and_two_pow_sub_one_eq_mod a 12
  rw [show (2^12-1 : Nat) = 4095 from rfl] at this
  rw [this]; exact Nat.mod_eq_of_lt h
theorem mod_sum {f g : W → Nat} {n : Nat} (s : Finset W) (h : ∀ w ∈ s, f w ≡ g w [MOD n]) :
    ∑ w ∈ s, f w ≡ ∑ w ∈ s, g w [MOD n] := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ni ih =>
    rw [sum_insert ni,sum_insert ni]
    exact (h _ (mem_insert_self _ _)).add (ih fun w m => h w (mem_insert_of_mem m))
theorem dsum_spec {g : W → Nat} (h : ∀ w, g w < 4096) (t : ∑ w, g w < big) :
    dsum (lan g) = ∑ w, g w := by
  let e : W → Nat := fun w => if ix w % 2 = 0 then g w else 0
  let o : W → Nat := fun w => if ix w % 2 = 0 then 0 else g w
  have he : ∀ w, e w < 4096 := fun w => by unfold e; split; exact h w; omega
  have ho : ∀ w, o w < 4096 := fun w => by unfold o; split; omega; exact h w
  have split : ∑ w, g w = ∑ w, e w + ∑ w, o w := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun w _ => ?_
    unfold e o; split <;> omega
  have a : lan g &&& me = lan e := by
    rw [me_lan]
    refine lan_mask h (fun w => by split <;> omega) he fun w => ?_
    unfold e; split
    · exact and_4095 (h w)
    · simp
  have b : lan g &&& mo = lan o := by
    rw [mo_lan]
    refine lan_mask h (fun w => by split <;> omega) ho fun w => ?_
    unfold o; split
    · simp
    · exact and_4095 (h w)
  have c : lan e ≡ ∑ w, e w [MOD big] := by
    rw [lan_sum]
    refine mod_sum _ fun w _ => ?_
    unfold e; split
    next z =>
      have : pos w = 24 * (ix w / 2) := by unfold pos; omega
      rw [this]; simpa using (pow_big (ix w / 2)).mul_left (g w)
    next => rw [Nat.zero_mul]
  have d : lan o = 4096 * ∑ w, o w * 2^(pos w - 12) := by
    rw [lan_sum,mul_sum]
    refine sum_congr rfl fun w _ => ?_
    unfold o; split
    · simp
    next z =>
      have : pos w = (pos w - 12) + 12 := by unfold pos; omega
      rw [this,Nat.pow_add,Nat.add_sub_cancel]; ring
  have f : ∑ w, o w * 2^(pos w - 12) ≡ ∑ w, o w [MOD big] := by
    refine mod_sum _ fun w _ => ?_
    unfold o; split
    · rw [Nat.zero_mul]
    next z =>
      have : pos w - 12 = 24 * (ix w / 2) := by unfold pos; omega
      rw [this]; simpa using (pow_big (ix w / 2)).mul_left (g w)
  show (lan g &&& me) % big + ((lan g &&& mo) / 4096) % big = _
  rw [a,b,d,Nat.mul_div_cancel_left _ (by omega),c,f,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega),split]
#print axioms dsum_spec
end D.L41
