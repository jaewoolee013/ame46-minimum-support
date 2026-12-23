import Num41
open Finset
namespace D.L41
set_option Elab.async false

/-- `n` lanes of twelve bits. -/
def lanes (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2^(12*n) * f n + lanes f n

theorem lanes_lt {f : Nat → Nat} (h : ∀ i, f i < 4096) : ∀ n, lanes f n < 2^(12*n)
  | 0 => by simp [lanes]
  | n+1 => by
    have a := lanes_lt h n
    have b := h n
    have e : 2^(12*(n+1)) = 2^(12*n) * 4096 := by rw [Nat.mul_succ,Nat.pow_add]
    rw [lanes,e]
    calc 2^(12*n) * f n + lanes f n < 2^(12*n) * f n + 2^(12*n) := by omega
      _ = 2^(12*n) * (f n + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ b

theorem lanes_testBit {f : Nat → Nat} (h : ∀ i, f i < 4096) (m : Nat) :
    ∀ n, (lanes f n).testBit m = (decide (m / 12 < n) && (f (m/12)).testBit (m % 12))
  | 0 => by simp [lanes]
  | n+1 => by
    rw [lanes,Nat.testBit_two_pow_mul_add _ (lanes_lt h n)]
    split
    next lt =>
      rw [lanes_testBit h m n]
      have a : m/12 < n+1 := by omega
      by_cases b : m/12 < n
      · simp [a,b]
      · omega
    next ge =>
      by_cases b : m/12 = n
      · have c : m - 12*n = m % 12 := by omega
        simp [b,c]
      · have a : ¬ m/12 < n+1 := by omega
        have big : f n < 2^(m-12*n) := lt_of_lt_of_le (h n)
          (show 2^12 ≤ _ from Nat.pow_le_pow_right (by omega) (by omega))
        rw [Nat.testBit_lt_two_pow big]
        simp [a]

theorem lanes_sum (f : Nat → Nat) : ∀ n, lanes f n = ∑ i ∈ range n, f i * 2^(12*i)
  | 0 => rfl
  | n+1 => by rw [lanes,lanes_sum f n,sum_range_succ,mul_comm]; ring

theorem lanes_add (f g : Nat → Nat) : ∀ n, lanes f n + lanes g n = lanes (fun i => f i + g i) n
  | 0 => rfl
  | n+1 => by simp only [lanes]; rw [← lanes_add f g n]; ring

def ofIx (n : Nat) : W := (pair (n/36),pair (n%36))
theorem ix_ofIx {n : Nat} (h : n < 1296) : ix (ofIx n) = n := by
  simp only [ofIx,ix,pair]; omega
theorem ofIx_ix (w : W) : ofIx (ix w) = w := ix_inj (ix_ofIx (ix_lt w))

/-- one lane per word -/
def lan (g : W → Nat) : Nat := lanes (fun i => g (ofIx i)) 1296

theorem lan_testBit {g : W → Nat} (h : ∀ w, g w < 4096) (m : Nat) :
    (lan g).testBit m = (decide (m / 12 < 1296) && (g (ofIx (m/12))).testBit (m % 12)) :=
  lanes_testBit (fun _ => h _) m _

theorem lan_at {g : W → Nat} (h : ∀ w, g w < 4096) (w : W) {j : Nat} (hj : j < 12) :
    (lan g).testBit (pos w + j) = (g w).testBit j := by
  have a : (pos w + j) / 12 = ix w := by unfold pos; omega
  have b : (pos w + j) % 12 = j := by unfold pos; omega
  rw [lan_testBit h,a,b,ofIx_ix]
  simp [ix_lt]
theorem lan_pos {g : W → Nat} (h : ∀ w, g w < 4096) (w : W) :
    (lan g).testBit (pos w) = (g w).testBit 0 := lan_at h w (j := 0) (by omega)

def wordEquiv : W ≃ Fin 1296 where
  toFun w := ⟨ix w,ix_lt w⟩
  invFun n := ofIx n
  left_inv := ofIx_ix
  right_inv n := Fin.ext (ix_ofIx n.2)

theorem lan_sum (g : W → Nat) : lan g = ∑ w, g w * 2^pos w := by
  rw [lan,lanes_sum,← Fin.sum_univ_eq_sum_range (fun i => g (ofIx i) * 2^(12*i)),
    ← wordEquiv.sum_comp]
  refine sum_congr rfl fun w _ => ?_
  show g (ofIx (ix w)) * 2^(12 * ix w) = _
  rw [ofIx_ix]; rfl

theorem lan_add (f g : W → Nat) : lan f + lan g = lan fun w => f w + g w := lanes_add _ _ _
theorem lan_mul (a : Nat) (g : W → Nat) : a * lan g = lan fun w => a * g w := by
  rw [lan_sum,lan_sum,mul_sum]
  exact sum_congr rfl fun w _ => by ring

theorem lan_mask {f g h : W → Nat} (hf : ∀ w, f w < 4096) (hg : ∀ w, g w < 4096)
    (hh : ∀ w, h w < 4096) (e : ∀ w, f w &&& g w = h w) : lan f &&& lan g = lan h := by
  apply Nat.eq_of_testBit_eq
  intro m
  rw [Nat.testBit_and,lan_testBit hf,lan_testBit hg,lan_testBit hh,← e,Nat.testBit_and]
  cases decide (m/12 < 1296) <;> simp

theorem ones_lan : ones = lan fun _ => 1 := by
  rw [lan_sum]; simp only [one_mul]; decide +kernel

/-- indicator lanes of a bit set -/
theorem pick (N : Nat) : N &&& ones = lan fun w => (N.testBit (pos w)).toNat := by
  have lt : ∀ w, ((fun w => (N.testBit (pos w)).toNat) w) < 4096 := fun w =>
    lt_of_le_of_lt (Bool.toNat_le _) (by omega)
  apply Nat.eq_of_testBit_eq
  intro m
  rw [Nat.testBit_and,ones_lan,lan_testBit (fun _ => by omega),lan_testBit lt]
  by_cases a : m/12 < 1296
  · by_cases b : m % 12 = 0
    · have c : pos (ofIx (m/12)) = m := by unfold pos; rw [ix_ofIx a]; omega
      rw [b,c]; cases N.testBit m <;> simp [a]
    · obtain ⟨j,e⟩ : ∃ j, m % 12 = j+1 := ⟨m%12-1,by omega⟩
      rw [e]; cases N.testBit (pos (ofIx (m/12))) <;> simp [Nat.testBit_succ]
  · simp [a]
#print axioms pick
end D.L41
