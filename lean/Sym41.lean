import Rule41
open Finset
namespace D.L41
set_option Elab.async false
noncomputable section
open Classical
variable {p : Par} {c : Conf} {s : St} {k : I} {r t a b : P} {w v : W} {x y : I} {e : Bool}

def sp (e : Bool) (x y : I) : P := bif e then (y,x) else (x,y)
def spn (e : Bool) (x y : Nat) : Nat := bif e then 6*y+x else 6*x+y
theorem spn_eq : spn e x.val y.val = idx (sp e x y) := by
  cases e <;> simp only [spn,sp,idx,cond_true,cond_false] <;> ring
/-- coordinate named by one side of a cut row -/
def axn (t : Nat) (e : Bool) : Nat :=
  match t with
  | 0 => bif e then 1 else 0
  | 1 => bif e then 2 else 0
  | 2 => bif e then 3 else 0
  | 3 => bif e then 2 else 1
  | 4 => bif e then 3 else 1
  | _ => bif e then 3 else 2
theorem axn_lt (t : Nat) (e : Bool) : axn t e < 4 := by
  unfold axn; split <;> cases e <;> decide
def ax (k : I) (e : Bool) : Fin 4 := ⟨axn k.val e,axn_lt _ _⟩
theorem pr_sp (k : I) (e : Bool) (w : W) : pr k w = sp e (rd (ax k e) w) (rd (ax k !e) w) := by
  rcases w with ⟨⟨a,b⟩,⟨c,d⟩⟩
  fin_cases k <;> cases e <;> rfl
theorem sp_inj {x' y' : I} (h : sp e x y = sp e x' y') : x = x' ∧ y = y' := by
  cases e <;> simp only [sp,cond_true,cond_false,Prod.mk.injEq] at h
  · exact h
  · exact h.symm

theorem open_count (c : Conf) (k : I) (e : Bool) (x : I) :
    (univ.filter fun y => ¬ c.hole k (sp e x y)).card = fc c (ax k e) x := by
  apply le_antisymm
  · have pick : ∀ y, ∃ w, ¬ c.hole k (sp e x y) → c.full w ∧ pr k w = sp e x y := by
      intro y
      by_cases h : c.hole k (sp e x y)
      · exact ⟨((0,0),(0,0)),fun n => (n h).elim⟩
      · have : ∃ d, c.full (slot k (sp e x y) d) := by
          by_contra n; exact h (hole_of n)
        obtain ⟨d,f⟩ := this
        exact ⟨_,fun _ => ⟨f,pr_slot _ _ _⟩⟩
    choose g hg using pick
    refine card_le_card_of_injOn g (fun y m => ?_) fun y m z n h => ?_
    · have m := (mem_filter.mp m).2
      have q := (hg y m).2; rw [pr_sp k e] at q
      exact mem_filter.mpr ⟨mem_univ _,(hg y m).1,(sp_inj q).1⟩
    · have m := (mem_filter.mp m).2; have n := (mem_filter.mp n).2
      have := (hg y m).2.symm.trans ((congrArg (pr k) h).trans (hg z n).2)
      exact (sp_inj this).2
  · refine card_le_card_of_injOn (fun w => rd (ax k !e) w) (fun w m => ?_) fun w m v n h => ?_
    · obtain ⟨_,f,q⟩ := mem_filter.mp m
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have := Conf.nohole_pr f k
      rw [pr_sp k e,q] at this; exact this
    · obtain ⟨_,f,q⟩ := mem_filter.mp m
      obtain ⟨_,g,z⟩ := mem_filter.mp n
      have same : pr k w = pr k v := by rw [pr_sp k e w,pr_sp k e v,q,z]; exact congrArg _ h
      by_contra ne
      exact full_apart f g (Ne.symm ne) k same.symm

def six (f : Nat → Bool) : Nat :=
  (f 0).toNat + (f 1).toNat + (f 2).toNat + (f 3).toNat + (f 4).toNat + (f 5).toNat
theorem six_card (f : Nat → Bool) : six f = (univ.filter fun y : I => f y.val = true).card := by
  have u : (univ : Finset I) = {0,1,2,3,4,5} := rfl
  have e (b : Bool) : (if b = true then 1 else 0) = b.toNat := by cases b <;> rfl
  rw [card_filter,u,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
    sum_insert (by decide),sum_insert (by decide),sum_singleton]
  simp only [e]
  show (f 0).toNat + (f 1).toNat + (f 2).toNat + (f 3).toNat + (f 4).toNat + (f 5).toNat =
    (f 0).toNat + ((f 1).toNat + ((f 2).toNat + ((f 3).toNat + ((f 4).toNat + (f 5).toNat))))
  omega

def each (f : Nat → St → St) (s : St) : St := f 0 (f 1 (f 2 (f 3 (f 4 (f 5 s)))))
theorem sat_each {f : Nat → St → St} (g : ∀ y : I, ∀ s, Sat c s → Sat c (f y.val s)) (h : Sat c s) :
    Sat c (each f s) :=
  g 0 _ (g 1 _ (g 2 _ (g 3 _ (g 4 _ (g 5 _ h)))))

/-- the open rows of a symbol are all known: the others are rows of holes -/
def fillR (cap t : Nat) (e : Bool) (x : Nat) (s : St) : St :=
  if Nat.ble 6 (six (fun y => tb s.U (pb t (spn e x y))) + cap) then
    each (fun y z => bif tb s.U (pb t (spn e x y)) &&
        Nat.ble (six (fun y => tb s.U (pb t (spn e x y))) + cap) 6 then z else setR t (spn e x y) z) s else s
theorem sat_fillR {cap : Nat} (h : Sat c s) (g : fc c (ax k e) x + cap ≤ 6) :
    Sat c (fillR cap k.val e x.val s) := by
  unfold fillR; split
  next le =>
    have le := Nat.le_of_ble_eq_true le
    rw [six_card] at le
    have sub : (univ.filter fun y : I => tb s.U (pb k.val (spn e x.val y.val)) = true) ⊆
        univ.filter fun y => ¬ c.hole k (sp e x y) := by
      intro y m
      have m := (mem_filter.mp m).2
      rw [tb_eq,spn_eq] at m
      exact mem_filter.mpr ⟨mem_univ _,h.u _ _ m⟩
    have eq := eq_of_subset_of_card_le sub (by rw [open_count]; omega)
    have top : Nat.ble (six (fun y => tb s.U (pb k.val (spn e x.val y))) + cap) 6 = true := by
      apply Nat.ble_eq_true_of_le; rw [six_card,eq,open_count]; exact g
    rw [top]; simp only [Bool.and_true]
    refine sat_each (fun y z hz => ?_) h
    by_cases m : tb s.U (pb k.val (spn e x.val y.val)) = true
    · rw [m]; exact hz
    · have : c.hole k (sp e x y) := by
        by_contra n
        have : y ∈ univ.filter fun y => ¬ c.hole k (sp e x y) := mem_filter.mpr ⟨mem_univ _,n⟩
        rw [← eq,mem_filter] at this; exact m this.2
      simp only [Bool.not_eq_true] at m
      rw [m,spn_eq]; exact sat_setR hz this
  next => exact h
/-- the hole rows of a symbol are all known: the others are open -/
def fillU (cap t : Nat) (e : Bool) (x : Nat) (s : St) : St :=
  if Nat.ble 6 (six (fun y => tb s.R (pb t (spn e x y))) + cap) then
    each (fun y z => bif tb s.R (pb t (spn e x y)) &&
        Nat.ble (six (fun y => tb s.R (pb t (spn e x y))) + cap) 6 then z else setU t (spn e x y) z) s else s
theorem sat_fillU {cap : Nat} (h : Sat c s) (g : cap ≤ fc c (ax k e) x) :
    Sat c (fillU cap k.val e x.val s) := by
  unfold fillU; split
  next le =>
    have le := Nat.le_of_ble_eq_true le
    rw [six_card] at le
    have sub : (univ.filter fun y : I => tb s.R (pb k.val (spn e x.val y.val)) = true) ⊆
        univ.filter fun y => ¬ ¬ c.hole k (sp e x y) := by
      intro y m
      have m := (mem_filter.mp m).2
      rw [tb_eq,spn_eq] at m
      exact mem_filter.mpr ⟨mem_univ _,not_not.mpr (h.r _ _ m)⟩
    have tot := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset I))
      (fun y => ¬ c.hole k (sp e x y))
    rw [open_count] at tot
    have six0 : (univ : Finset I).card = 6 := rfl
    have eq := eq_of_subset_of_card_le sub (by omega)
    have top : Nat.ble (six (fun y => tb s.R (pb k.val (spn e x.val y))) + cap) 6 = true := by
      apply Nat.ble_eq_true_of_le; rw [six_card,eq]; omega
    rw [top]; simp only [Bool.and_true]
    refine sat_each (fun y z hz => ?_) h
    by_cases m : tb s.R (pb k.val (spn e x.val y.val)) = true
    · rw [m]; exact hz
    · have : ¬ c.hole k (sp e x y) := by
        intro n
        have : y ∈ univ.filter fun y => ¬ ¬ c.hole k (sp e x y) :=
          mem_filter.mpr ⟨mem_univ _,not_not.mpr n⟩
        rw [← eq] at this; exact m (mem_filter.mp this).2
      simp only [Bool.not_eq_true] at m
      rw [m,spn_eq]; exact sat_setU hz this
  next => exact h

/-- a symbol with a known row of holes, or any symbol when `all` is set -/
def alive (all : Bool) (t : Nat) (e : Bool) (x t' : Nat) (e' : Bool) (y' : Nat) (s : St) : Bool :=
  all || (Nat.beq (axn t e) (axn t' e') && tb s.R (pb t' (spn e' x y')))
theorem alive_spec {k' : I} {e' : Bool} (g : Good p c) (h : Sat c s)
    (m : alive p.all k.val e x.val k'.val e' y.val s = true) : fc c (ax k e) x + p.lo ≤ 6 := by
  refine (g.act _ x).resolve_left fun f => ?_
  rw [alive,Bool.or_eq_true,Bool.and_eq_true] at m
  rcases m with m | ⟨m,n⟩
  · exact g.all m _ _ f
  · have a : ax k e = ax k' e' := Fin.ext (Nat.eq_of_beq_eq_true m)
    rw [tb_eq,spn_eq] at n
    have hy := h.r _ _ n
    have z := open_count c k' e' x
    rw [← a,f] at z
    have : (univ.filter fun y => ¬ c.hole k' (sp e' x y)) = univ :=
      eq_of_subset_of_card_le (filter_subset _ _) (by rw [z]; rfl)
    have q := mem_univ (α := I) y; rw [← this,mem_filter] at q; exact q.2 hy
def r9 (q : Par) (t : Nat) (e : Bool) (x t' : Nat) (e' : Bool) (y' : Nat) (s : St) : St :=
  if alive q.all t e x t' e' y' s then fillR q.lo t e x s else s
theorem s9 {k' : I} {e' : Bool} (g : Good p c) (h : Sat c s) :
    Sat c (r9 p k.val e x.val k'.val e' y.val s) := by
  unfold r9; split
  next m => exact sat_fillR h (alive_spec g h m)
  next => exact h

def isK (K : List Nat) : Bool := match K with | [] => false | _ => true
/-- exact profile of the first coordinate -/
def rK (K : List Nat) (t : Nat) (x : Nat) (up : Bool) (s : St) : St :=
  if isK K && Nat.beq (axn t false) 0 then
    bif up then fillU (Nat.sub 6 (K.getD x 0)) t false x s else fillR (K.getD x 0) t false x s
  else s
theorem sK {up : Bool} (g : Good p c) (h : Sat c s) : Sat c (rK p.K k.val x.val up s) := by
  unfold rK; split
  next m =>
    rw [Bool.and_eq_true] at m
    have ne : p.K ≠ [] := by intro z; rw [z] at m; exact Bool.noConfusion m.1
    have a : ax k false = 0 := Fin.ext (Nat.eq_of_beq_eq_true m.2)
    have z := g.K ne x
    cases up
    · exact sat_fillR h (by rw [a,z])
    · refine sat_fillU h ?_
      rw [a]; show 6 - _ ≤ _; omega
  next => exact h

/-- two residual words never differ in one coordinate only (thin case) -/
def line (t r a : Nat) (e : Bool) : Nat :=
  let f := fun y => bit (12 * wn t r (bif e then 6*y + a%6 else 6*(a/6)+y))
  Nat.lor (f 0) (Nat.lor (f 1) (Nat.lor (f 2) (Nat.lor (f 3) (Nat.lor (f 4) (f 5)))))
def r8 (thin : Bool) (t r a : Nat) (e : Bool) (s : St) : St :=
  if thin && at' s.D t r a then cutA (minus (line t r a e) (bit (12 * wn t r a))) s else s
theorem line_spec (h : (line k.val (idx r) (idx a) e).testBit (pos w) = true) :
    ∃ y : I, w = slot k r (bif e then (y,a.2) else (a.1,y)) := by
  have step (y : I) (h : (bit (12 * wn k.val (idx r)
      (bif e then 6*y.val + idx a%6 else 6*(idx a/6)+y.val))).testBit (pos w) = true) :
      w = slot k r (bif e then (y,a.2) else (a.1,y)) := by
    have z : (bif e then 6*y.val + idx a%6 else 6*(idx a/6)+y.val) =
        idx (bif e then (y,a.2) else (a.1,y)) := by
      cases e <;> simp only [cond_true,cond_false,idx] <;> omega
    rw [z,wn_eq] at h; exact (bit_pos h).symm
  simp only [line,or_tb,Bool.or_eq_true] at h
  rcases h with h|h|h|h|h|h
  · exact ⟨0,step 0 h⟩
  · exact ⟨1,step 1 h⟩
  · exact ⟨2,step 2 h⟩
  · exact ⟨3,step 3 h⟩
  · exact ⟨4,step 4 h⟩
  · exact ⟨5,step 5 h⟩
theorem near (k : I) (r a : P) (e : Bool) (y : I) : ∃ i : Fin 4, ∀ j, j ≠ i →
    rd j (slot k r (bif e then (y,a.2) else (a.1,y))) = rd j (slot k r a) := by
  refine ⟨ax (op k) (!e),fun j ne => ?_⟩
  fin_cases k <;> cases e <;> fin_cases j <;> first | rfl | exact (ne rfl).elim
theorem s8 (g : Good p c) (h : Sat c s) : Sat c (r8 p.thin k.val (idx r) (idx a) e s) := by
  unfold r8; split
  next m =>
    rw [Bool.and_eq_true,at_eq] at m
    refine sat_cutA h fun w f => ?_
    rw [minus_tb,wn_eq]
    by_cases l : (line k.val (idx r) (idx a) e).testBit (pos w) = true
    · obtain ⟨y,rfl⟩ := line_spec l
      obtain ⟨i,n⟩ := near k r a e y
      have := g.tri m.1 i _ _ f (h.d _ m.2) n
      rw [this,bit_tb]; simp [pos]
    · simp only [Bool.not_eq_true] at l; rw [l]; rfl
  next => exact h
#print axioms s8
end
end D.L41
