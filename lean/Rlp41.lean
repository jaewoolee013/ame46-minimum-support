import Lin41
open Finset
namespace D.L41
set_option Elab.async false
set_option maxRecDepth 20000
noncomputable section
open Classical
variable {p : Par} {c : Conf} {s : St} {k : I} {w v : W}

def known (s : St) : Finset W := univ.filter fun w => s.D.testBit (pos w) = true
theorem known_card (s : St) : dsum (Nat.land s.D ones) = (known s).card := by
  have lt : ∀ w, (s.D.testBit (pos w)).toNat < 4096 := fun w => lt_of_le_of_lt (Bool.toNat_le _) (by omega)
  have e : ∑ w, (s.D.testBit (pos w)).toNat = (known s).card := by
    rw [known,card_filter]; refine sum_congr rfl fun w _ => ?_
    cases s.D.testBit (pos w) <;> rfl
  have le : (known s).card ≤ 1296 := (card_le_univ _).trans (by rw [Fintype.card_congr wordEquiv]; simp)
  show dsum (s.D &&& ones) = _
  rw [pick,dsum_spec lt (by rw [e]; unfold big; omega),e]
theorem known_sum (s : St) (y : Nat) :
    dsum (Nat.land (Nat.mul (Nat.land s.D ones) 4095) (val y)) = ∑ w ∈ known s, wt y w := by
  let g : W → Nat := fun w => if s.D.testBit (pos w) = true then wt y w else 0
  have lt : ∀ w, g w < 4096 := fun w => by have := wt_lt y w; unfold g; split <;> omega
  have e : ∑ w, g w = ∑ w ∈ known s, wt y w := by rw [known,sum_filter]
  have le : ∑ w, g w < big := by
    have : ∑ w, g w ≤ ∑ _w : W, 1530 := sum_le_sum fun w _ => by
      have := wt_lt y w; unfold g; split <;> omega
    rw [sum_const,card_univ,Fintype.card_congr wordEquiv] at this
    simp at this; unfold big; omega
  show dsum (((s.D &&& ones) * 4095) &&& val y) = _
  rw [pick,mul_comm,lan_mul,val_eq,lan_mask (h := g) (fun w => ?_) (fun w => ?_) lt fun w => ?_,
    dsum_spec lt le,e]
  · cases s.D.testBit (pos w) <;> simp
  · have := wt_lt y w; omega
  · have := wt_lt y w
    unfold g; cases h : s.D.testBit (pos w)
    · simp
    · rw [Nat.and_comm]; exact and_4095 (by omega)

theorem al_lt (α : Nat) : Nat.mod α 2048 < 2048 := Nat.mod_lt _ (by omega)
theorem ok_spec {f : W → Nat} {y N : Nat} (hf : ∀ w, f w < 2048)
    (h : incl N (under (lan f) 2048 (val y)) = true) (m : N.testBit (pos w) = true) : wt y w ≤ f w := by
  have z := incl_tb h m
  rw [val_eq] at z
  have := under_spec hf (by omega) (fun w => (wt_lt y w).trans (by omega)) z
  omega
theorem low_spec {f : W → Nat} {y : Nat} (hf : ∀ w, f w < 2048)
    (h : wt y w = f w) : (under (lan f) 2047 (val y)).testBit (pos w) = false := by
  by_contra z
  rw [Bool.not_eq_false,val_eq] at z
  have := under_spec hf (by omega) (fun w => (wt_lt y w).trans (by omega)) z
  omega

theorem slp {mode : Bool} {α β y : Nat} (g : Good p c) (h : Sat c s) : Sat c (lpr p mode α β y s) := by
  unfold lpr; split
  swap; · exact h
  next ok =>
  rw [Bool.and_eq_true,flat_eq,thrB_eq] at ok
  obtain ⟨okA,okB⟩ := ok
  have hB : ∀ w, c.full w → wt y w ≤ bw p.K β w := fun w f =>
    ok_spec (bw_lt _ _) okB (h.b w f)
  have hf := capF_eq g β
  have main : 2 * ysum y ≤ Nat.add (room p mode (Nat.mod α 2048) (val y) s.D) (Nat.mul 2 (capF p β)) ∧
      (2 * ysum y = Nat.add (room p mode (Nat.mod α 2048) (val y) s.D) (Nat.mul 2 (capF p β)) →
        (∀ w, c.res w → (mode = true → w ∉ known s) → wt y w = Nat.mod α 2048) ∧
        ∀ w, c.full w → wt y w = bw p.K β w) := by
    cases mode
    · rw [cond_false] at okA
      have z := bound0 g (fun w r => ok_spec (f := fun _ => Nat.mod α 2048) (fun _ => al_lt α) okA (h.a w r)) hB hf
      show 2 * ysum y ≤ 2 * Nat.mod α 2048 * p.q + 2 * capF p β ∧
        (2 * ysum y = 2 * Nat.mod α 2048 * p.q + 2 * capF p β → _)
      refine ⟨by have := z.1; nlinarith,fun q => ?_⟩
      have := z.2 (by nlinarith)
      exact ⟨fun w r _ => this.1 w r,this.2⟩
    · rw [cond_true] at okA
      have z := bound1 g (known s) (fun w m => h.d w (mem_filter.mp m).2)
        (fun w r n => ok_spec (f := fun _ => Nat.mod α 2048) (fun _ => al_lt α) okA (by
          rw [minus_tb,h.a w r]
          have : s.D.testBit (pos w) = false := by
            by_contra q; exact n (mem_filter.mpr ⟨mem_univ _,by simpa using q⟩)
          rw [this]; rfl)) hB hf
      have e : Nat.add (room p true (Nat.mod α 2048) (val y) s.D) (Nat.mul 2 (capF p β)) =
          Nat.mod α 2048 * (p.X - (known s).card) + ∑ w ∈ known s, wt y w + 2 * capF p β := by
        show Nat.mod α 2048 * (p.X - dsum _) + dsum _ + 2 * _ = _
        rw [known_card,known_sum]
      rw [e]
      refine ⟨z.1,fun q => ?_⟩
      have := z.2 q
      exact ⟨fun w r n => this.1 w r (n rfl),this.2⟩
  revert main
  generalize Nat.add (room p mode (Nat.mod α 2048) (val y) s.D) (Nat.mul 2 (capF p β)) = T
  rintro ⟨a,b⟩
  unfold settle
  have nb : Nat.blt T (Nat.mul 2 (ysum y)) = false := by
    by_contra z
    rw [Bool.not_eq_false] at z
    have : T < 2 * ysum y := Nat.le_of_ble_eq_true z
    omega
  rw [nb,cond_false]
  cases e : Nat.beq T (Nat.mul 2 (ysum y))
  · exact h
  rw [cond_true]
  obtain ⟨ea,eb⟩ := b (Nat.eq_of_beq_eq_true e).symm
  exact {
    a := fun w r => by
      show (minus _ _).testBit _ = true
      rw [minus_tb,h.a w r,flat_eq]
      cases mode
      · rw [cond_false,low_spec (fun _ => al_lt α) (ea w r (fun z => Bool.noConfusion z))]; rfl
      · rw [cond_true,minus_tb]
        by_cases m : s.D.testBit (pos w) = true
        · rw [m]; simp
        · have n : w ∉ known s := fun z => m (mem_filter.mp z).2
          rw [low_spec (fun _ => al_lt α) (ea w r fun _ => n)]; rfl
    b := fun w f => by
      show (minus _ _).testBit _ = true
      rw [minus_tb,h.b w f,thrB_eq,low_spec (bw_lt _ _) (eb w f)]; rfl
    d := h.d
    f := h.f
    r := h.r
    u := h.u }
#print axioms slp
end
end D.L41
