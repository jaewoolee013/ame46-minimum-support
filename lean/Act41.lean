import Rlp41
open Finset
namespace D.L41
set_option Elab.async false
noncomputable section
variable {p : Par} {c : Conf} {s : St} {k : I} {w v : W}

namespace Move
/-- cut whose rows name coordinates `i`, `j` in this order; the flag records a swap -/
def kd (i j : Fin 4) : I × Bool :=
  match i.val, j.val with
  | 0,1 => (0,false) | 1,0 => (0,true)
  | 0,2 => (1,false) | 2,0 => (1,true)
  | 0,3 => (2,false) | 3,0 => (2,true)
  | 1,2 => (3,false) | 2,1 => (3,true)
  | 1,3 => (4,false) | 3,1 => (4,true)
  | 2,3 => (5,false) | _,_ => (5,true)
theorem kd_spec : ∀ i j : Fin 4, i ≠ j → ax (kd i j).1 (kd i j).2 = i ∧ ax (kd i j).1 (!(kd i j).2) = j := by
  decide
theorem ax_ne : ∀ k : I, ax k false ≠ ax k true := by decide
theorem km_op' : ∀ i j i' j' : Fin 4, i ≠ j → i ≠ i' → i ≠ j' → j ≠ i' → j ≠ j' → i' ≠ j' →
    (kd i' j').1 = op (kd i j).1 := by
  have z : ∀ i j i' j' : Fin 4, [i,j,i',j'].Nodup → (kd i' j').1 = op (kd i j).1 := by decide
  intro i j i' j' a b c d e f
  exact z i j i' j' (by simp [a,b,c,d,e,f])
theorem ax_op : ∀ k : I, ax k false ≠ ax k true ∧ ax k false ≠ ax (op k) false ∧
    ax k false ≠ ax (op k) true ∧ ax k true ≠ ax (op k) false ∧ ax k true ≠ ax (op k) true ∧
    ax (op k) false ≠ ax (op k) true := by decide
end Move
open Classical

/-! Relabellings: coordinate `j` of the image is `sig (src j)` applied to coordinate `src j`. -/
structure G where
  src : Nat
  inv : Nat
  tab : Nat
def sr (n j : Nat) : Nat := Nat.mod (Nat.shiftRight n (Nat.mul 2 j)) 4
def sig (n i x : Nat) : Nat := Nat.mod (Nat.shiftRight n (Nat.mul 3 (Nat.add (Nat.mul 6 i) x))) 8

def all4 (f : Nat → Bool) : Bool := f 0 && (f 1 && (f 2 && f 3))
theorem all4_spec {f : Nat → Bool} (h : all4 f = true) (i : Fin 4) : f i.val = true := by
  simp only [all4,Bool.and_eq_true] at h
  obtain ⟨a,b,c,d⟩ := h
  fin_cases i <;> assumption
def all6' (f : Nat → Bool) : Bool := f 0 && (f 1 && (f 2 && (f 3 && (f 4 && f 5))))
theorem all6'_spec {f : Nat → Bool} (h : all6' f = true) (i : I) : f i.val = true := by
  simp only [all6',Bool.and_eq_true] at h
  obtain ⟨a,b,c,d,e,g⟩ := h
  fin_cases i <;> assumption
/-- permutation tests, and preservation of the profile when there is one -/
def G.ok (g : G) (K : List Nat) : Bool :=
  all4 (fun j => Nat.beq (sr g.inv (sr g.src j)) j && Nat.beq (sr g.src (sr g.inv j)) j) &&
  (all4 (fun i => all6' fun x => Nat.ble (sig g.tab i x) 5 &&
      Nat.beq (Nat.land (Nat.shiftRight (Nat.lor (bit (sig g.tab i 0)) (Nat.lor (bit (sig g.tab i 1))
        (Nat.lor (bit (sig g.tab i 2)) (Nat.lor (bit (sig g.tab i 3)) (Nat.lor (bit (sig g.tab i 4))
          (bit (sig g.tab i 5))))))) x) 1) 1) &&
   (!isK K || (Nat.beq (sr g.src 0) 0 && all6' fun x => Nat.beq (K.getD (sig g.tab 0 x) 0) (K.getD x 0))))

/-- the same data as maps of coordinates and symbols -/
structure Move where
  s : Fin 4 → Fin 4
  t : Fin 4 → Fin 4
  st : ∀ j, s (t j) = j
  ts : ∀ j, t (s j) = j
  f : Fin 4 → I → I
  inj : ∀ i, Function.Injective (f i)

def mk4 (f : Fin 4 → I) : W := ((f 0,f 1),(f 2,f 3))
theorem rd_mk (f : Fin 4 → I) (i : Fin 4) : rd i (mk4 f) = f i := by fin_cases i <;> rfl
theorem mk_rd (w : W) : mk4 (fun i => rd i w) = w := rfl
theorem rd_ext {w v : W} (h : ∀ i, rd i w = rd i v) : w = v := by
  rw [← mk_rd w,← mk_rd v]; congr 1; funext i; exact h i

namespace Move
variable (g : Move)
def em (w : W) : W := mk4 fun j => g.f (g.s j) (rd (g.s j) w)
theorem rd_em (j : Fin 4) (w : W) : rd j (g.em w) = g.f (g.s j) (rd (g.s j) w) := rd_mk _ _
theorem rd_em' (i : Fin 4) (w : W) : rd (g.t i) (g.em w) = g.f i (rd i w) := by rw [rd_em,g.st]
theorem em_inj : Function.Injective g.em := fun w v h => rd_ext fun i =>
  g.inj i (by rw [← rd_em',← rd_em',h])
theorem em_bij : Function.Bijective g.em := Finite.injective_iff_bijective.mp g.em_inj

theorem t_inj : Function.Injective g.t := fun a b h => by rw [← g.st a,← g.st b,h]
def km (k : I) : I := (kd (g.t (ax k false)) (g.t (ax k true))).1
def kf (k : I) : Bool := (kd (g.t (ax k false)) (g.t (ax k true))).2
def rm (k : I) (r : P) : P := sp (g.kf k) (g.f (ax k false) r.1) (g.f (ax k true) r.2)
theorem pr_em (k : I) (w : W) : pr (g.km k) (g.em w) = g.rm k (pr k w) := by
  have z := kd_spec (g.t (ax k false)) (g.t (ax k true)) fun e => ax_ne k (g.t_inj e)
  have q := pr_sp k false w
  rw [pr_sp (g.km k) (g.kf k) (g.em w)]
  change ax (g.km k) (g.kf k) = _ ∧ ax (g.km k) (!g.kf k) = _ at z
  rw [z.1,z.2,rd_em',rd_em',q]; rfl
theorem rm_inj (k : I) : Function.Injective (g.rm k) := fun r s h => by
  have := sp_inj h
  exact Prod.ext (g.inj _ this.1) (g.inj _ this.2)
theorem row_iff (k : I) (r : P) (w : W) : pr k w = r ↔ pr (g.km k) (g.em w) = g.rm k r := by
  rw [pr_em]; exact ⟨fun h => by rw [h],fun h => g.rm_inj k h⟩

theorem km_op (k : I) : g.km (op k) = op (g.km k) := by
  obtain ⟨a,b,c,d,e,f⟩ := ax_op k
  have n := g.t_inj
  exact km_op' _ _ _ _ (n.ne a) (n.ne b) (n.ne c) (n.ne d) (n.ne e) (n.ne f)

theorem row_total (h : W → ℝ) (k : I) (r : P) :
    ∑ d, h (slot k r d) = ∑ w ∈ univ.filter (fun w => pr k w = r), h w := by
  symm
  rw [sum_filter,sum_slot k,sum_eq_single r]
  · simp only [pr_slot,if_true]
  · intro s _ ne; simp only [pr_slot,if_neg ne,sum_const_zero]
  · intro n; exact (n (mem_univ _)).elim
theorem pull_total (h : W → ℝ) (k : I) (r : P) :
    ∑ d, h (g.em (slot k r d)) = ∑ d, h (slot (g.km k) (g.rm k r) d) := by
  rw [row_total (fun w => h (g.em w)),row_total h]
  refine sum_bij (fun w _ => g.em w) (fun w m => ?_) (fun _ _ _ _ e => g.em_inj e) (fun v m => ?_)
    fun _ _ => rfl
  · exact mem_filter.mpr ⟨mem_univ _,(g.row_iff k r w).mp (mem_filter.mp m).2⟩
  · obtain ⟨w,rfl⟩ := g.em_bij.2 v
    exact ⟨w,mem_filter.mpr ⟨mem_univ _,(g.row_iff k r w).mpr (mem_filter.mp m).2⟩,rfl⟩

/-- pull a configuration back along a relabelling -/
def pull (c : Conf) : Conf where
  m w := c.m (g.em w)
  nn w := c.nn _
  unit k r := by rw [pull_total g c.m]; exact c.unit _ _
  meet k r s a ne h1 h2 := by
    let k' := g.km k
    have cols (u : P) (d : P) : slot k' (g.rm k u) (pr (op k') (g.em (slot k u d))) = g.em (slot k u d) := by
      have := slot_pr k' (g.em (slot k u d))
      rwa [show pr k' (g.em (slot k u d)) = g.rm k u by rw [pr_em,pr_slot]] at this
    have col (u : P) (d : P) : pr (op k') (g.em (slot k u d)) = g.rm (op k) d := by
      have := g.pr_em (op k) (slot k u d)
      rw [km_op] at this
      rw [this]; congr 1; rw [← flip k u d,pr_slot]
    simp only [col] at cols
    rw [← cols] at h1 h2
    obtain ⟨d,nd,x,y⟩ := c.meet k' _ _ _ ((g.rm_inj k).ne ne) h1 h2
    obtain ⟨b,rfl⟩ := (Finite.injective_iff_surjective.mp (g.rm_inj (op k))) d
    refine ⟨b,fun e => nd (by rw [e]),?_,?_⟩
    · rw [← cols]; exact x
    · rw [← cols]; exact y

theorem pull_full : (g.pull c).full w ↔ c.full (g.em w) := Iff.rfl
theorem pull_res : (g.pull c).res w ↔ c.res (g.em w) := Iff.rfl
theorem pull_hole {r : P} : (g.pull c).hole k r ↔ c.hole (g.km k) (g.rm k r) := by
  constructor
  · intro h d f
    obtain ⟨w,e⟩ := g.em_bij.2 (slot (g.km k) (g.rm k r) d)
    have q : pr k w = r := (g.row_iff k r w).mpr (by rw [e,pr_slot])
    have := slot_pr k w
    rw [q] at this
    refine h (pr (op k) w) ?_
    rw [this]; show c.full (g.em w); rw [e]; exact f
  · intro h d f
    have q := g.pr_em k (slot k r d)
    rw [pr_slot] at q
    have := slot_pr (g.km k) (g.em (slot k r d))
    rw [q] at this
    refine h (pr (op (g.km k)) (g.em (slot k r d))) ?_
    rw [this]; exact f
theorem pull_fc (i : Fin 4) (x : I) : fc (g.pull c) i x = fc c (g.t i) (g.f i x) := by
  refine card_bij (fun w _ => g.em w) (fun w m => ?_) (fun _ _ _ _ e => g.em_inj e) fun v m => ?_
  · obtain ⟨_,f,e⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨mem_univ _,f,by rw [rd_em',e]⟩
  · obtain ⟨w,rfl⟩ := g.em_bij.2 v
    obtain ⟨_,f,e⟩ := mem_filter.mp m
    rw [rd_em'] at e
    exact ⟨w,mem_filter.mpr ⟨mem_univ _,f,g.inj i e⟩,rfl⟩
theorem pull_card (q : W → Prop) :
    (univ.filter fun w => q (g.em w)).card = (univ.filter fun w => q w).card := by
  refine card_bij (fun w _ => g.em w) (fun w m => ?_) (fun _ _ _ _ e => g.em_inj e) fun v m => ?_
  · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩
  · obtain ⟨w,rfl⟩ := g.em_bij.2 v
    exact ⟨w,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩,rfl⟩

theorem pull_good (h : Good p c) (q : p.K ≠ [] → g.t 0 = 0 ∧ ∀ x, p.K.getD (g.f 0 x).val 0 = p.K.getD x.val 0) :
    Good p (g.pull c) where
  nf := by rw [show (univ.filter fun w => (g.pull c).full w).card = _ from g.pull_card c.full]; exact h.nf
  nr := by rw [show (univ.filter fun w => (g.pull c).res w).card = _ from g.pull_card c.res]; exact h.nr
  act i x := by rw [pull_fc]; exact h.act _ _
  all a i x := by rw [pull_fc]; exact h.all a _ _
  half t w r := h.half t _ r
  tri t i w v r r' e := g.em_inj (h.tri t (g.t i) _ _ r r' fun j ne => by
    have ne' : g.s j ≠ i := fun z => ne (by rw [← z,g.ts])
    rw [rd_em,rd_em,e _ ne'])
  K ne a := by
    obtain ⟨a0,b⟩ := q ne
    rw [pull_fc,a0,← b a]; exact h.K ne _
  hb i x := by rw [pull_fc]; exact h.hb _ _
  tw i x y ne := by
    obtain ⟨w',v',hx,hy,o,st⟩ := h.tw (g.t i) (g.f i x) (g.f i y) fun z => ne (g.inj i z)
    obtain ⟨w,rfl⟩ := g.em_bij.surjective w'
    obtain ⟨v,rfl⟩ := g.em_bij.surjective v'
    have a (j : Fin 4) (u : W) : rd (g.t j) (g.em u) = g.f j (rd j u) := by rw [rd_em]; congr 1 <;> rw [g.st]
    rw [a] at hx hy
    refine ⟨w,v,g.inj i hx,g.inj i hy,fun j nj => g.inj j ?_,st⟩
    rw [← a,← a]
    exact o _ fun z => nj (by rw [← g.st j,z,g.st])
end Move
#print axioms Move.pull_good
end
end D.L41
