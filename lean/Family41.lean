import Norm41
import Residual
import Interface39
open Finset
namespace D.L41
set_option Elab.async false
noncomputable section
open Classical
variable {c : Conf} {ψ : State}

/-! ### Every profile is on the list -/
/-- sorted lists of `n` entries from 0,2,3,4,5,6 that are at least `lo` and have sum `s` -/
def rows : Nat → Nat → Nat → List (List Nat)
  | 0, _, s => bif Nat.beq s 0 then [[]] else []
  | n+1, lo, s => [0,2,3,4,5,6].flatMap fun a =>
      bif Nat.ble lo a && Nat.ble a s then (rows n a (s-a)).map (a :: ·) else []
theorem rows_nil : [] ∈ rows 0 lo 0 := List.mem_singleton.mpr rfl
theorem rows_cons {n lo s a : Nat} {l : List Nat} (h : l ∈ rows n a s) (la : lo ≤ a) (l6 : a ≤ 6) (n1 : a ≠ 1) :
    a :: l ∈ rows (n+1) lo (a+s) := by
  unfold rows
  refine List.mem_flatMap.mpr ⟨a,?_,?_⟩
  · have : a = 0 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rw [Nat.ble_eq_true_of_le la,Nat.ble_eq_true_of_le (Nat.le_add_right a s),Nat.add_sub_cancel_left]
    exact List.mem_map.mpr ⟨l,h,rfl⟩

/-- parameters attached to a profile -/
def par (q X : Nat) (K : List Nat) : Par where
  q := q
  X := X
  lo := bif Nat.beq (K.getD 0 0) 0 then 2 else K.getD 0 0
  all := !Nat.beq (K.getD 0 0) 0
  thin := false
  K := K
  hi := bif Nat.beq (K.getD 0 0) 0 then 6 else K.getD 5 0
/-- parameters attached to the smallest hole count alone; `t` records that there is no excess -/
def tpar (q X : Nat) (t : Bool) (d : Nat) : Par where
  q := q
  X := X
  lo := bif Nat.beq d 0 then 2 else d
  all := !Nat.beq d 0
  thin := t
  K := []
  hi := bif Nat.beq q 18 && Nat.beq d 3 then 3 else 6

/-- first normalisation: the leading coordinate is sorted and contains the smallest hole count -/
theorem lead {p : Par} (hK : p.K = []) (h : Good p c) : ∃ c', Good p c' ∧
    (∀ a b : I, a ≤ b → 6 - fc c' 0 a ≤ 6 - fc c' 0 b) ∧ ∀ i x, 6 - fc c' 0 0 ≤ 6 - fc c' i x := by
  obtain ⟨⟨i0,x0⟩,_,min⟩ := exists_min_image (univ : Finset (Fin 4 × I)) (fun z => 6 - fc c z.1 z.2)
    ⟨(0,0),mem_univ _⟩
  obtain ⟨f,hf,sf⟩ := sorts fun x => 6 - fc c i0 x
  refine ⟨(front i0 f hf).pull c,Move.pull_good _ h fun n => (n hK).elim,?_,?_⟩
  · intro a b l; rw [front_fc,front_fc]; exact sf a b l
  · intro i x
    rw [front_fc,Move.pull_fc]
    obtain ⟨a,ha⟩ := Finite.injective_iff_surjective.mp hf x0
    have h0 := sf 0 a (Fin.zero_le _)
    have h1 := min ((front i0 f hf).t i,(front i0 f hf).f i x) (mem_univ _)
    simp only [ha] at h0 h1
    exact h0.trans h1

/-- the same with a bound for all other symbols: among the coordinates that contain the smallest
hole count, the leading one is chosen to have the largest hole count -/
theorem leadMax {p : Par} (hK : p.K = []) (h : Good p c) (hq : p.q ≤ 18) : ∃ c', Good p c' ∧
    (∀ a b : I, a ≤ b → 6 - fc c' 0 a ≤ 6 - fc c' 0 b) ∧ (∀ i x, 6 - fc c' 0 0 ≤ 6 - fc c' i x) ∧
    (6 - fc c' 0 0 ≠ 0 → ∀ i x, 6 - fc c' i x ≤ 6 - fc c' 0 5) := by
  let H (i : Fin 4) (x : I) : ℕ := 6 - fc c i x
  obtain ⟨⟨i1,x1⟩,_,min⟩ := exists_min_image (univ : Finset (Fin 4 × I)) (fun z => H z.1 z.2) ⟨(0,0),mem_univ _⟩
  have min (i : Fin 4) (x : I) : H i1 x1 ≤ H i x := min (i,x) (mem_univ _)
  obtain ⟨⟨i0,x0⟩,m0,max⟩ := exists_max_image
    ((univ : Finset (Fin 4 × I)).filter fun z => ∃ y, H z.1 y = H i1 x1) (fun z => H z.1 z.2)
    ⟨(i1,x1),mem_filter.mpr ⟨mem_univ _,x1,rfl⟩⟩
  obtain ⟨y0,hy0⟩ := (mem_filter.mp m0).2
  obtain ⟨f,hf,sf⟩ := sorts (H i0)
  have sur := Finite.injective_iff_surjective.mp hf
  have first : H i0 (f 0) = H i1 x1 := by
    obtain ⟨a,ha⟩ := sur y0
    have := sf 0 a (Fin.zero_le _)
    rw [ha] at this
    exact le_antisymm (this.trans hy0.le) (min _ _)
  have last (x : I) : H i0 x ≤ H i0 (f 5) := by
    obtain ⟨a,rfl⟩ := sur x
    exact sf a 5 (Fin.le_last a)
  refine ⟨(front i0 f hf).pull c,Move.pull_good _ h fun n => (n hK).elim,?_,?_,?_⟩
  · intro a b l; rw [front_fc,front_fc]; exact sf a b l
  · intro i x
    rw [front_fc,Move.pull_fc]
    exact first.le.trans (min _ _)
  · intro nz i x
    rw [front_fc,Move.pull_fc]
    rw [front_fc] at nz
    generalize (front i0 f hf).t i = j
    generalize (front i0 f hf).f i x = y
    show H j y ≤ H i0 (f 5)
    by_cases has : ∃ z, H j z = H i1 x1
    · exact (max (j,y) (mem_filter.mpr ⟨mem_univ _,has⟩)).trans (last x0)
    have two : 2 ≤ H i1 x1 := by
      have a := fc_ne5 c i1 x1; have b := fc_le c i1 x1
      have n : H i1 x1 ≠ 0 := by rw [← first]; exact nz
      simp only [H] at n ⊢; omega
    have big (z : I) : 3 ≤ H j z := by
      have a := min j z
      have b : H j z ≠ H i1 x1 := fun e => has ⟨z,e⟩
      omega
    have count (i : Fin 4) : (∑ x, H i x) = p.q := by
      have n := h.nf
      rw [← fc_sum c i] at n
      have t : ∑ x, (H i x + fc c i x) = ∑ _x : I, 6 := sum_congr rfl fun x _ => by
        have := fc_le c i x; simp only [H]; omega
      rw [sum_add_distrib] at t
      have u : ∑ _x : I, 6 = 36 := by simp [I]
      omega
    have three (z : I) : H j z = 3 := by
      by_contra ne
      have lt : ∑ _x : I, 3 < ∑ x, H j x :=
        sum_lt_sum (fun x _ => big x) ⟨z,mem_univ _,lt_of_le_of_ne (big z) (Ne.symm ne)⟩
      have u : ∑ _x : I, 3 = 18 := by simp [I]
      have := count j
      omega
    have q18 : p.q = 18 := by
      have a : ∑ x, H j x = ∑ _x : I, 3 := sum_congr rfl fun x _ => three x
      have u : ∑ _x : I, 3 = 18 := by simp [I]
      have := count j
      omega
    rw [three]
    by_contra small
    have low (x : I) : H i0 x ≤ 2 := by have := last x; omega
    have a : ∑ x, H i0 x ≤ ∑ _x : I, 2 := sum_le_sum fun x _ => low x
    have u : ∑ _x : I, 2 = 12 := by simp [I]
    have := count i0
    omega

theorem act_of {d : Nat} (h : ∀ i x, fc c i x = 6 ∨ fc c i x + 2 ≤ 6)
    (m : ∀ i x, d ≤ 6 - fc c i x) (i : Fin 4) (x : I) :
    fc c i x = 6 ∨ fc c i x + (bif Nat.beq d 0 then 2 else d) ≤ 6 := by
  cases e : Nat.beq d 0
  · right
    show fc c i x + d ≤ 6
    have := m i x; have := fc_le c i x; omega
  · exact h i x
theorem all_of {d : Nat} (m : ∀ i x, d ≤ 6 - fc c i x) (h : (!Nat.beq d 0) = true) (i : Fin 4) (x : I) :
    fc c i x ≠ 6 := by
  have nd : d ≠ 0 := by rintro rfl; exact absurd h (by decide)
  have := m i x; omega

/-- when all four sums are 18 and no symbol has fewer than three holes, every symbol has three -/
theorem three_each {p : Par} (g : Good p c) (q18 : p.q = 18) (m : ∀ i x, 3 ≤ 6 - fc c i x) (i : Fin 4) (x : I) :
    6 ≤ fc c i x + 3 := by
  have n := g.nf
  rw [← fc_sum c i,q18] at n
  have up (y : I) : fc c i y ≤ 3 := by have := m i y; omega
  by_contra lt
  have low : fc c i x < 3 := by omega
  have t : ∑ y, fc c i y < ∑ _y : I, 3 := sum_lt_sum (fun y _ => up y) ⟨x,mem_univ _,low⟩
  have : ∑ _y : I, 3 = 18 := by simp [I]
  omega

/-- a configuration without a profile leads to a start state of a listed profile -/
theorem profile {q X : Nat} (g : Good ⟨q,X,2,false,false,[],6⟩ c) (hq : q ≤ 18) :
    ∃ K ∈ rows 6 0 q, ∃ c', Good (par q X K) c' ∧ Holds c' (base (K.getD 0 0)) := by
  obtain ⟨c1,g1,sorted,least,most⟩ := leadMax rfl g hq
  let H (a : I) : Nat := 6 - fc c1 0 a
  let K : List Nat := [H 0,H 1,H 2,H 3,H 4,H 5]
  have le (a : I) := fc_le c1 0 a
  have hK (a : I) : K.getD a.val 0 = H a := by fin_cases a <;> rfl
  have h0 : K.getD 0 0 = H 0 := rfl
  have sum : H 0 + (H 1 + (H 2 + (H 3 + (H 4 + (H 5 + 0))))) = q := by
    have s := fc_sum c1 0
    have n := g1.nf
    rw [← s] at n
    have u : (univ : Finset I) = {0,1,2,3,4,5} := rfl
    rw [u,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
      sum_insert (by decide),sum_insert (by decide),sum_singleton] at n
    have l0 := le 0; have l1 := le 1; have l2 := le 2; have l3 := le 3; have l4 := le 4; have l5 := le 5
    simp only [H]
    change _ + q = 36 at n
    omega
  have n1 (a : I) : H a ≠ 1 := by
    have := fc_ne5 c1 0 a; have := le a; simp only [H]; omega
  have l6 (a : I) : H a ≤ 6 := Nat.sub_le _ _
  have mem : K ∈ rows 6 0 q := by
    rw [← sum]
    exact rows_cons (rows_cons (rows_cons (rows_cons (rows_cons (rows_cons rows_nil
      (sorted 4 5 (by decide)) (l6 _) (n1 _)) (sorted 3 4 (by decide)) (l6 _) (n1 _))
      (sorted 2 3 (by decide)) (l6 _) (n1 _)) (sorted 1 2 (by decide)) (l6 _) (n1 _))
      (sorted 0 1 (by decide)) (l6 _) (n1 _)) (Nat.zero_le _) (l6 _) (n1 _)
  have g2 : Good (par q X K) c1 := {
    nf := g1.nf
    nr := g1.nr
    act := act_of (fun i x => fc_act c1 i x) least
    all := all_of least
    half := fun t => Bool.noConfusion t
    tri := fun t => Bool.noConfusion t
    K := fun _ a => by
      show fc c1 0 a + K.getD a.val 0 = 6
      rw [hK]; have := le a; simp only [H]; omega
    hb := fun i x => by
      show 6 ≤ fc c1 i x + (bif Nat.beq (K.getD 0 0) 0 then 6 else K.getD 5 0)
      rw [h0]
      cases e : Nat.beq (H 0) 0
      · have nz : H 0 ≠ 0 := by rintro z; rw [z] at e; exact absurd e (by decide)
        have m : 6 - fc c1 i x ≤ H 5 := most nz i x
        show 6 ≤ fc c1 i x + H 5
        omega
      · exact Nat.le_add_left _ _
    tw := g1.tw }
  obtain ⟨f,hf,f0,hold⟩ := straighten (c := c1) (H 0) (by simp only [H]; have := le 0; omega)
  exact ⟨K,mem,_,Move.pull_good (back f hf) g2 fun _ => ⟨rfl,fun x => by
    show K.getD (f 0 x).val 0 = _; rw [f0]; rfl⟩,hold⟩

theorem slimProfile {q X : Nat} {t : Bool} (g : Good ⟨q,X,2,false,t,[],6⟩ c) (hq : q < 24) :
    ∃ d ∈ [0,2,3], ∃ c', (6*d ≤ q ∧ Good (tpar q X t d) c') ∧ Holds c' (base d) := by
  obtain ⟨c1,g1,sorted,least⟩ := lead rfl g
  have le (a : I) := fc_le c1 0 a
  have six : 6 * (6 - fc c1 0 0) ≤ q := by
    have s := fc_sum c1 0
    have n := g1.nf
    rw [← s] at n
    change _ + q = 36 at n
    have : ∑ y, fc c1 0 y ≤ ∑ _y : I, fc c1 0 0 := sum_le_sum fun y _ => by
      have := least 0 y; have := fc_le c1 0 y; have := fc_le c1 0 0; omega
    have t : ∑ _y : I, fc c1 0 0 = 6 * fc c1 0 0 := by simp [I]
    have := fc_le c1 0 0
    omega
  have small : 6 - fc c1 0 0 ≤ 3 := by omega
  have n1 := fc_ne5 c1 0 0
  have l0 := le 0
  refine ⟨6 - fc c1 0 0,?_,?_⟩
  · have : 6 - fc c1 0 0 = 0 ∨ 6 - fc c1 0 0 = 2 ∨ 6 - fc c1 0 0 = 3 := by omega
    rcases this with e | e | e <;> rw [e] <;> decide
  have g2 : Good (tpar q X t (6 - fc c1 0 0)) c1 := {
    nf := g1.nf
    nr := g1.nr
    act := act_of (fun i x => fc_act c1 i x) least
    all := all_of least
    half := g1.half
    tri := g1.tri
    K := fun n => (n rfl).elim
    hb := fun i x => by
      show 6 ≤ fc c1 i x + (bif Nat.beq q 18 && Nat.beq (6 - fc c1 0 0) 3 then 3 else 6)
      cases e : Nat.beq q 18 && Nat.beq (6 - fc c1 0 0) 3
      · exact Nat.le_add_left _ _
      rw [Bool.and_eq_true] at e
      have three := Nat.eq_of_beq_eq_true e.2
      exact three_each g1 (Nat.eq_of_beq_eq_true e.1) (fun i y => three ▸ least i y) i x
    tw := g1.tw }
  obtain ⟨f,hf,f0,hold⟩ := straighten (c := c1) (6 - fc c1 0 0) (by omega)
  exact ⟨_,⟨six,Move.pull_good (back f hf) g2 fun n => (n rfl).elim⟩,hold⟩

/-! ### From states to profiles -/
theorem conf_good {q X : Nat} (h : AME ψ) (least : ∀ φ, AME φ → support ψ ≤ support φ)
    (hq : D.q ψ = q) (hX : residual ψ ≤ X) : Good ⟨q,X,2,false,false,[],6⟩ (conf ψ h) where
  nf := by rw [← hq]; exact (conf_reads h).nf h
  nr := by rw [(conf_reads h).nr]; exact hX
  act := fc_act _
  all t := Bool.noConfusion t
  half t := Bool.noConfusion t
  tri t := Bool.noConfusion t
  K n := (n rfl).elim
  hb _ _ := Nat.le_add_left _ _
  tw := (conf_reads h).tw h least

theorem exclude {q e X : Nat} (hX : 2*q+e ≤ X) (h18 : q ≤ 18)
    (dead : ∀ K ∈ rows 6 0 q, Dead (par q X K) (base (K.getD 0 0))) : Interface39.excludes q e := by
  intro ψ ⟨h,small,least⟩ hq he
  have r : residual ψ ≤ X := by
    have := (budget h small).1
    unfold excess at he; omega
  obtain ⟨K,m,c,g,s⟩ := profile (conf_good h least hq r) h18
  exact dead K m c g s

/-- without excess every residual word may be given mass one half -/
def slim (ψ : State) (h : AME ψ) (zero : excess ψ = 0) : Conf where
  m w := if ψ w = 0 then 0 else if D.full ψ w then 1 else 1/2
  nn w := by split; exact le_rfl; split <;> norm_num
  unit k r := by
    by_cases one : ∃ a, D.full ψ (slot k r a)
    · obtain ⟨a,ha⟩ := one
      rw [sum_eq_single a]
      · rw [if_neg (D.full_nz ha),if_pos ha]
      · intro b _ ne; rw [if_pos (unique_full h k r a ha b ne)]
      · intro n; exact (n (mem_univ _)).elim
    · have none (a : P) : ¬ D.full ψ (slot k r a) := fun f => one ⟨a,f⟩
      have hr : r ∈ holes ψ k := by
        rw [holes,mem_compl,mem_image]
        rintro ⟨w,hw,rfl⟩
        exact none (Cover.proj (opp k) w) (by rw [recover]; exact memX.mp hw)
      have two : (used ψ k r).card = 2 := by
        apply le_antisymm _ (twice h hr)
        have le : (used ψ k r).card - 2 ≤ loss (holes ψ k) (used ψ k) :=
          single_le_sum (f := fun x => (used ψ k x).card - 2) (fun _ _ => Nat.zero_le _) hr
        rw [excess_sum h,zero] at le
        omega
      calc _ = ∑ a, if ψ (slot k r a) ≠ 0 then (1/2 : ℝ) else 0 := by
            refine sum_congr rfl fun a _ => ?_
            rw [if_neg (none a)]
            by_cases z : ψ (slot k r a) = 0 <;> simp [z]
        _ = 1 := by
            rw [← sum_filter,sum_const]
            change (used ψ k r).card • (1/2 : ℝ) = 1
            rw [two]; norm_num
  meet k r s c ne hr hs := by
    have z (w : W) : (if ψ w = 0 then (0:ℝ) else if D.full ψ w then 1 else 1/2) ≠ 0 ↔ ψ w ≠ 0 := by
      by_cases a : ψ w = 0
      · simp [a]
      · by_cases b : D.full ψ w <;> simp [a,b]
    simp only [z] at hr hs ⊢
    exact share h k r s c ne hr hs

theorem slim_reads (h : AME ψ) (zero : excess ψ = 0) : Reads ψ (slim ψ h zero) where
  nz w := by
    show (if ψ w = 0 then (0:ℝ) else if D.full ψ w then 1 else 1/2) ≠ 0 ↔ ψ w ≠ 0
    by_cases a : ψ w = 0
    · simp [a]
    · by_cases b : D.full ψ w <;> simp [a,b]
  full w := by
    show (if ψ w = 0 then (0:ℝ) else if D.full ψ w then 1 else 1/2) = 1 ↔ D.full ψ w
    by_cases b : D.full ψ w
    · simp [D.full_nz b,b]
    · by_cases a : ψ w = 0 <;> simp [a,b]

theorem slim_good {q : Nat} (h : AME ψ) (least : ∀ φ, AME φ → support ψ ≤ support φ)
    (hq : D.q ψ = q) (zero : excess ψ = 0) (hX : residual ψ ≤ 2*q) :
    Good ⟨q,2*q,2,false,true,[],6⟩ (slim ψ h zero) where
  nf := by rw [← hq]; exact (slim_reads h zero).nf h
  nr := by rw [(slim_reads h zero).nr]; exact hX
  act := fc_act _
  all t := Bool.noConfusion t
  half _ w r := by
    obtain ⟨a,b⟩ := ((slim_reads h zero).res w).mp r
    show (if ψ w = 0 then (0:ℝ) else if D.full ψ w then 1 else 1/2) = 1/2
    rw [if_neg a,if_neg b]
  tri _ i w v r r' e := by
    have a := (((slim_reads h zero).res w).mp r).1
    have b := (((slim_reads h zero).res v).mp r').1
    refine zero_inj h least zero (axis i) a b ?_
    rcases w with ⟨⟨w0,w1⟩,⟨w2,w3⟩⟩; rcases v with ⟨⟨v0,v1⟩,⟨v2,v3⟩⟩
    fin_cases i
    · have e1 : w1 = v1 := e 1 (by decide)
      have e2 : w2 = v2 := e 2 (by decide)
      have e3 : w3 = v3 := e 3 (by decide)
      subst e1 e2 e3; rfl
    · have e1 : w0 = v0 := e 0 (by decide)
      have e2 : w2 = v2 := e 2 (by decide)
      have e3 : w3 = v3 := e 3 (by decide)
      subst e1 e2 e3; rfl
    · have e1 : w0 = v0 := e 0 (by decide)
      have e2 : w1 = v1 := e 1 (by decide)
      have e3 : w3 = v3 := e 3 (by decide)
      subst e1 e2 e3; rfl
    · have e1 : w0 = v0 := e 0 (by decide)
      have e2 : w1 = v1 := e 1 (by decide)
      have e3 : w2 = v2 := e 2 (by decide)
      subst e1 e2 e3; rfl
  K n := (n rfl).elim
  hb _ _ := Nat.le_add_left _ _
  tw := (slim_reads h zero).tw h least

theorem excludeSlim {q : Nat} (hq : q < 24)
    (dead : ∀ d ∈ [0,2,3], 6*d ≤ q → Dead (tpar q (2*q) true d) (base d)) : Interface39.excludes q 0 := by
  intro ψ ⟨h,small,least⟩ hq' he
  have r : residual ψ ≤ 2*q := by
    unfold excess at he; omega
  obtain ⟨d,m,c,⟨l,g⟩,s⟩ := slimProfile (slim_good h least hq' he r) hq
  exact dead d m l c g s
/-- the same reduction without the sorted profile -/
theorem excludeLoose {q e X : Nat} (hq : q < 24) (hX : 2*q+e ≤ X)
    (dead : ∀ d ∈ [0,2,3], 6*d ≤ q → Dead (tpar q X false d) (base d)) : Interface39.excludes q e := by
  intro ψ ⟨h,small,least⟩ hq' he
  have r : residual ψ ≤ X := by
    have := (budget h small).1
    unfold excess at he; omega
  obtain ⟨d,m,c,⟨l,g⟩,s⟩ := slimProfile (conf_good h least hq' r) hq
  exact dead d m l c g s
#print axioms excludeLoose
#print axioms exclude
#print axioms excludeSlim
end
end D.L41
