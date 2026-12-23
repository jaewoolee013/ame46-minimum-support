import Real41
import Cert41
import Mathlib.Data.Fintype.Sum
open Finset
namespace D.L41
set_option Elab.async false
noncomputable section
open Classical
variable {p : Par} {c : Conf}

/-! ### Sorting the symbols of a coordinate -/
theorem sorts (h : I → ℕ) : ∃ f : I → I, Function.Injective f ∧ ∀ a b, a ≤ b → h (f a) ≤ h (f b) := by
  let key (x : I) : ℕ := 6 * h x + x.val
  let rk (x : I) : ℕ := (univ.filter fun y => key y < key x).card
  have mono {x y : I} (l : key x < key y) : rk x < rk y := by
    refine card_lt_card ⟨fun z m => ?_,fun t => ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.trans l⟩
    · exact lt_irrefl _ (mem_filter.mp (t (mem_filter.mpr ⟨mem_univ x,l⟩))).2
  have lt (x : I) : rk x < 6 := by
    have : rk x < (univ : Finset I).card :=
      card_lt_card ⟨filter_subset _ _,fun t => lt_irrefl _ (mem_filter.mp (t (mem_univ x))).2⟩
    simpa [I] using this
  let g (x : I) : I := ⟨rk x,lt x⟩
  have inj : Function.Injective g := by
    intro x y e
    have e : rk x = rk y := congrArg Fin.val e
    by_contra ne
    rcases lt_trichotomy (key x) (key y) with l | l | l
    · exact absurd (mono l) (by omega)
    · exact ne (Fin.ext (by simp only [key] at l; omega))
    · exact absurd (mono l) (by omega)
  have sur := Finite.injective_iff_surjective.mp inj
  choose f hf using sur
  refine ⟨f,fun a b e => by rw [← hf a,← hf b,e],fun a b le => ?_⟩
  rcases eq_or_lt_of_le le with rfl | l
  · exact le_rfl
  have r : rk (f a) < rk (f b) := by
    have u : (g (f a)).val < (g (f b)).val := by rw [hf,hf]; exact l
    exact u
  by_contra! n
  have : key (f b) < key (f a) := by simp only [key]; omega
  exact absurd (mono this) (by omega)

/-- exchange coordinate 0 with `i0` and rename the symbols of the new first coordinate -/
def front (i0 : Fin 4) (f : I → I) (hf : Function.Injective f) : Move where
  s := Equiv.swap 0 i0
  t := Equiv.swap 0 i0
  st j := Equiv.swap_apply_self 0 i0 j
  ts j := Equiv.swap_apply_self 0 i0 j
  f i := if i = 0 then f else id
  inj i := by split; exacts [hf,Function.injective_id]
theorem front_fc (i0 : Fin 4) (f : I → I) (hf : Function.Injective f) (x : I) :
    fc ((front i0 f hf).pull c) 0 x = fc c i0 (f x) := by
  rw [Move.pull_fc]
  show fc c (Equiv.swap 0 i0 0) ((if (0:Fin 4) = 0 then f else id) x) = _
  rw [Equiv.swap_apply_left,if_pos rfl]

/-- rename the symbols of the last three coordinates -/
def back (f : Fin 4 → I → I) (hf : ∀ i, Function.Injective (f i)) : Move where
  s := id
  t := id
  st _ := rfl
  ts _ := rfl
  f := f
  inj := hf

/-- the start state for a first symbol with `d` holes -/
def base (d : Nat) : Req :=
  ⟨if d = 0 then [] else [0],((List.range 6).filter (d ≤ ·)).map (43 * ·),
    (List.range 3).flatMap fun t => ((List.range d).filter (1 ≤ ·)).map (36 * t + ·),[],[]⟩

theorem ofIx_diag (i : I) : ofIx (43 * i.val) = ((0,i),(i,i)) := by revert i; decide

theorem extend (s : Finset I) (f : I → I) (h : Set.InjOn f s) :
    ∃ g : I → I, Function.Injective g ∧ ∀ i ∈ s, g i = f i := by
  obtain ⟨g,hg⟩ := Finset.exists_equiv_extend_of_card_eq (α := I) (t := (univ : Finset I)) (s := s) (f := f)
    card_univ.symm (subset_univ _) h
  exact ⟨fun i => (g i).1,fun a b e => g.injective (Subtype.ext e),hg⟩

theorem coord (j : Fin 4) (nj : j ≠ 0) {w v : W} (hw : rd 0 w = 0) (hv : rd 0 v = 0) (e : rd j w = rd j v) :
    ∃ k, pr k w = pr k v := by
  obtain ⟨k,b,h1,h2⟩ := ax_pair 0 j nj
  exact ⟨k,by rw [pr_sp k b,pr_sp k b,h1,h2,hw,hv,e]⟩

/-- every configuration whose first symbol has `d` holes can be renamed into the start state -/
theorem straighten (d : Nat) (hd : fc c 0 0 + d = 6) :
    ∃ f : Fin 4 → I → I, ∃ hf : ∀ i, Function.Injective (f i), f 0 = id ∧ Holds ((back f hf).pull c) (base d) := by
  have cardT : (univ.filter fun i : I => d ≤ i.val).card = fc c 0 0 := by
    have : ∀ d : Nat, d ≤ 6 → (univ.filter fun i : I => d ≤ i.val).card = 6 - d := by
      intro d h
      have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [this d (by omega)]; omega
  let e := Finset.equivOfCardEq cardT
  have res : d ≠ 0 → ∃ r, c.res r ∧ rd 0 r = 0 := by
    intro nd
    have : ∃ y, c.hole 0 (sp false 0 y) := by
      by_contra t
      have t : ∀ y, ¬ c.hole 0 (sp false 0 y) := fun y m => t ⟨y,m⟩
      have a := open_count c 0 false 0
      rw [filter_true_of_mem fun y _ => t y] at a
      change _ = fc c 0 0 at a
      simp [I] at a
      omega
    obtain ⟨y,hy⟩ := this
    obtain ⟨a,_,_,ha,_⟩ := two_res hy
    exact ⟨_,ha,rfl⟩
  obtain ⟨r,hr⟩ : ∃ r, d ≠ 0 → c.res r ∧ rd 0 r = 0 := by
    by_cases nd : d = 0
    · exact ⟨((0,0),(0,0)),fun n => (n nd).elim⟩
    · obtain ⟨r,h⟩ := res nd; exact ⟨r,fun _ => h⟩
  let w (i : I) : W := if h : d ≤ i.val then (e ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩).1 else r
  have wf (i : I) (h : d ≤ i.val) : c.full (w i) ∧ rd 0 (w i) = 0 := by
    have := (mem_filter.mp (e ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩).2).2
    simp only [w,dif_pos h]; exact this
  have wr (nd : d ≠ 0) : w 0 = r := by
    simp only [w]; rw [dif_neg]; show ¬ d ≤ 0; omega
  have winj (i j : I) (hi : d ≤ i.val) (hj : d ≤ j.val) (s : w i = w j) : i = j := by
    simp only [w,dif_pos hi,dif_pos hj] at s
    exact congrArg Subtype.val (e.injective (Subtype.ext s))
  have wsur (v : W) (f : c.full v) (z : rd 0 v = 0) : ∃ i : I, d ≤ i.val ∧ w i = v := by
    obtain ⟨⟨i,hi⟩,q⟩ := e.surjective ⟨v,mem_filter.mpr ⟨mem_univ _,f,z⟩⟩
    have hi' := (mem_filter.mp hi).2
    exact ⟨i,hi',by simp only [w,dif_pos hi']; rw [q]⟩
  let S : Finset I := univ.filter fun i => d ≤ i.val ∨ i = 0
  have on (j : Fin 4) (nj : j ≠ 0) : Set.InjOn (fun i => rd j (w i)) S := by
    have key (a b : I) (ha : d ≤ a.val) (hb : d ≤ b.val) (q : rd j (w a) = rd j (w b)) : a = b := by
      by_contra ne
      obtain ⟨k,hk⟩ := coord j nj (wf a ha).2 (wf b hb).2 q
      exact full_apart (wf b hb).1 (wf a ha).1 (fun s => ne (winj _ _ ha hb s)) k hk
    have key0 (b : I) (nd : d ≠ 0) (hb : d ≤ b.val) (q : rd j (w 0) = rd j (w b)) : False := by
      rw [wr nd] at q
      obtain ⟨k,hk⟩ := coord j nj (hr nd).2 (wf b hb).2 q
      exact Conf.nohole_pr (wf b hb).1 k (hk ▸ Conf.hole_pr (hr nd).1 k)
    intro a ha b hb q
    have ha := (mem_filter.mp (mem_coe.mp ha)).2; have hb := (mem_filter.mp (mem_coe.mp hb)).2
    by_cases la : d ≤ a.val <;> by_cases lb : d ≤ b.val
    · exact key a b la lb q
    · obtain rfl := hb.resolve_left lb
      exact (key0 a (fun z => lb (by omega)) la q.symm).elim
    · obtain rfl := ha.resolve_left la
      exact (key0 b (fun z => la (by omega)) lb q).elim
    · rw [ha.resolve_left la,hb.resolve_left lb]
  have pick : ∀ j : Fin 4, ∃ g : I → I, Function.Injective g ∧ (j = 0 → g = id) ∧
      (j ≠ 0 → ∀ i ∈ S, g i = rd j (w i)) := by
    intro j
    by_cases nj : j = 0
    · exact ⟨id,Function.injective_id,fun _ => rfl,fun n => (n nj).elim⟩
    · obtain ⟨g,a,b⟩ := extend S _ (on j nj)
      exact ⟨g,a,fun n => (nj n).elim,fun _ => b⟩
  choose f hf f0 fS using pick
  refine ⟨f,hf,f0 0 rfl,?_⟩
  have word (i : I) (hi : i ∈ S) : (back f hf).em ((0,i),(i,i)) = w i := by
    have z : rd 0 (w i) = 0 := by
      rcases (mem_filter.mp hi).2 with h | rfl
      · exact (wf i h).2
      · by_cases nd : d = 0
        · exact (wf 0 (by omega)).2
        · rw [wr nd]; exact (hr nd).2
    refine rd_ext fun j => ?_
    rw [Move.rd_em]
    show f j (rd j ((0,i),(i,i))) = _
    by_cases nj : j = 0
    · subst nj; rw [f0 0 rfl,z]; rfl
    · rw [← fS j nj i hi]; congr 1
      revert nj; fin_cases j <;> intro nj
      · exact (nj rfl).elim
      · rfl
      · rfl
      · rfl
  have zero (nd : d ≠ 0) : (0 : I) ∈ S := mem_filter.mpr ⟨mem_univ _,.inr rfl⟩
  constructor
  · intro n hn
    by_cases nd : d = 0
    · simp [base,nd] at hn
    · simp only [base,if_neg nd,List.mem_singleton] at hn
      subst hn
      show c.res ((back f hf).em (ofIx (43 * (0 : I).val)))
      rw [ofIx_diag,word 0 (zero nd),wr nd]; exact (hr nd).1
  · intro n hn
    simp only [base,List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq] at hn
    obtain ⟨i,⟨li,di⟩,rfl⟩ := hn
    show c.full ((back f hf).em (ofIx (43 * (⟨i,li⟩ : I).val)))
    rw [ofIx_diag,word _ (mem_filter.mpr ⟨mem_univ _,.inl di⟩)]
    exact (wf _ di).1
  · intro m hm
    simp only [base,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq] at hm
    obtain ⟨t,ht,y,⟨hy,_⟩,rfl⟩ := hm
    have hy6 : y < 6 := by omega
    intro x full
    have ek : kk (36 * t + y) = (⟨t,by omega⟩ : I) := Fin.ext (by show (36*t+y)/36%6 = t; omega)
    have er : rr (36 * t + y) = ((0 : I),(⟨y,hy6⟩ : I)) := by
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · show (36*t+y)%36/6%6 = 0; omega
      · show (36*t+y)%36%6 = y; omega
    rw [ek,er] at full
    generalize hv : slot (⟨t,by omega⟩ : I) ((0 : I),(⟨y,hy6⟩ : I)) x = v at full
    have full' : c.full ((back f hf).em v) := full
    obtain ⟨j,nj,h0,hj⟩ : ∃ j : Fin 4, j ≠ 0 ∧ rd 0 v = 0 ∧ rd j v = ⟨y,hy6⟩ := by
      subst hv
      have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact ⟨1,by decide,rfl,rfl⟩
      · exact ⟨2,by decide,rfl,rfl⟩
      · exact ⟨3,by decide,rfl,rfl⟩
    have h0' : rd 0 ((back f hf).em v) = 0 := by
      rw [Move.rd_em]; show f 0 (rd 0 v) = 0; rw [f0 0 rfl,h0]; rfl
    obtain ⟨i,di,ew⟩ := wsur _ full' h0'
    have a : rd j ((back f hf).em v) = f j ⟨y,hy6⟩ := by
      rw [Move.rd_em]; show f j (rd j v) = _; rw [hj]
    rw [← ew,← fS j nj i (mem_filter.mpr ⟨mem_univ _,.inl di⟩)] at a
    have := hf j a
    rw [this] at di; simp only at di; omega
  · intro m hm; simp [base] at hm
  · intro m hm; simp [base] at hm
#print axioms straighten
end
end D.L41
