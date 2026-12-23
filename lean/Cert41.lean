import Act41
open Finset
namespace D.L41
set_option Elab.async false
set_option maxRecDepth 20000
noncomputable section
open Classical
variable {p : Par} {c : Conf} {s : St} {k : I} {w v : W}

/-! Requirements of a search state, and what it means that no configuration meets them. -/
structure Req where
  D : List Nat
  F : List Nat
  R : List Nat
  U : List Nat
  P : List Nat
def kk (m : Nat) : I := ⟨m / 36 % 6,Nat.mod_lt _ (by decide)⟩
def rr (m : Nat) : P := pair (m % 36)
structure Holds (c : Conf) (q : Req) : Prop where
  d : ∀ n ∈ q.D, c.res (ofIx n)
  f : ∀ n ∈ q.F, c.full (ofIx n)
  r : ∀ m ∈ q.R, c.hole (kk m) (rr m)
  u : ∀ m ∈ q.U, ¬ c.hole (kk m) (rr m)
  p : ∀ m ∈ q.P, ∀ w, pr (kk m) w = rr m → c.res w → ∃ n ∈ q.D, ofIx n = w
def Dead (p : Par) (q : Req) : Prop := ∀ c, Good p c → Holds c q → False

theorem ix_mod (n : Nat) : ix (ofIx n) = n % 1296 := by simp only [ofIx,ix,pair]; omega
theorem idx_rr (m : Nat) : idx (rr m) = m % 36 := idx_pair (Nat.mod_lt _ (by decide))

def wm (n : Nat) : Nat := Nat.mod n 1296
def wbits : List Nat → Nat
  | [] => 0
  | n :: l => Nat.lor (bit (12 * wm n)) (wbits l)
theorem wbits_spec : ∀ {l : List Nat} {w : W}, (wbits l).testBit (pos w) = true ↔ ∃ n ∈ l, ofIx n = w
  | [], w => by simp [wbits]
  | n :: l, w => by
    rw [wbits,or_tb,Bool.or_eq_true,wbits_spec,List.exists_mem_cons_iff]
    refine or_congr ?_ Iff.rfl
    rw [show wm n = ix (ofIx n) from (ix_mod n).symm]
    exact ⟨bit_pos,by rintro rfl; rw [bit_tb]; exact decide_eq_true rfl⟩

def loop (f : Nat → St → St) : List Nat → St → St
  | [], s => s
  | n :: l, s => loop f l (f n s)
theorem sat_loop {f : Nat → St → St} : ∀ {l : List Nat} {s : St},
    (∀ n ∈ l, ∀ s, Sat c s → Sat c (f n s)) → Sat c s → Sat c (loop f l s)
  | [], _, _, h => h
  | n :: l, _, g, h => sat_loop (l := l) (fun m a => g m (List.mem_cons_of_mem _ a)) (g n List.mem_cons_self _ h)

def tt (m : Nat) : Nat := Nat.mod (Nat.div m 36) 6
def rm36 (m : Nat) : Nat := Nat.mod m 36
def start : St := ⟨ones,ones,0,0,0,0⟩
def init (q : Req) : St :=
  loop (fun m => cutA (minus (rmask (tt m) (rm36 m)) (wbits q.D))) q.P
    (loop (fun m => setU (tt m) (rm36 m)) q.U
      (loop (fun m => setR (tt m) (rm36 m)) q.R
        (loop (fun n => learnF (wm n)) q.F (loop (fun n => learnD (wm n)) q.D start))))
theorem sat_start (c : Conf) : Sat c start where
  a w _ := by show ones.testBit _ = true; rw [ones_lan,lan_pos fun _ => by omega]; rfl
  b w _ := by show ones.testBit _ = true; rw [ones_lan,lan_pos fun _ => by omega]; rfl
  d w h := by change (0:Nat).testBit _ = true at h; simp at h
  f w h := by change (0:Nat).testBit _ = true at h; simp at h
  r k r h := by change (0:Nat).testBit _ = true at h; simp at h
  u k r h := by change (0:Nat).testBit _ = true at h; simp at h
theorem sat_init {q : Req} (h : Holds c q) : Sat c (init q) := by
  have wn' (n : Nat) : wm n = ix (ofIx n) := (ix_mod n).symm
  have r' (m : Nat) : rm36 m = idx (rr m) := (idx_rr m).symm
  refine sat_loop (fun m a s z => ?_) (sat_loop (fun m a s z => ?_) (sat_loop (fun m a s z => ?_)
    (sat_loop (fun n a s z => ?_) (sat_loop (fun n a s z => ?_) (sat_start c)))))
  · rw [r']
    refine sat_cutA z fun w f => ?_
    show (minus (rmask (kk m).val _) _).testBit _ = false
    rw [minus_tb]
    by_cases t : (rmask (kk m).val (idx (rr m))).testBit (pos w) = true
    · rw [wbits_spec.mpr (h.p m a w (rmask_tb t) f)]; simp
    · simp only [Bool.not_eq_true] at t; rw [t]; rfl
  · rw [r']; exact sat_setU (k := kk m) z (h.u m a)
  · rw [r']; exact sat_setR (k := kk m) z (h.r m a)
  · rw [wn']; exact sat_learnF z (h.f n a)
  · rw [wn']; exact sat_learnD z (h.d n a)

/-! Step codes: kind + 16*(t + 6*(r + 36*(s + 36*(a + 36*b)))). -/
def e2 (n : Nat) : Bool := Nat.beq (Nat.mod (Nat.div n 6) 2) 1
def d6 (n : Nat) : Nat := Nat.mod n 6
def rule5 (p : Par) (e t r s' a b : Nat) (s : St) : St :=
  match e with
  | 0 => r0 t r s
  | 1 => r1 t r a s
  | 2 => r2 t r a s
  | 3 => r3 t r a b s
  | 4 => r4 t r a s
  | 5 => r5 t r s' a s
  | 6 => r6 t r s' a b s
  | 7 => r7 p.thin t r a b s
  | 8 => r8 p.thin t r a (e2 s') s
  | 9 => r9 p t (e2 r) (d6 r) (d6 s') (e2 a) (d6 a) s
  | 10 => rK p.K t (d6 r) (e2 r) s
  | _ => s
def rule (p : Par) (n : Nat) (s : St) : St :=
  let m := Nat.div n 16
  let m1 := Nat.div m 6
  let m2 := Nat.div m1 36
  let m3 := Nat.div m2 36
  let m4 := Nat.div m3 36
  rule5 p (Nat.mod n 16) (Nat.mod m 6) (rm36 m1) (rm36 m2) (rm36 m3) (rm36 m4) s
theorem sat_rule (n : Nat) (g : Good p c) (h : Sat c s) : Sat c (rule p n s) := by
  have r' (m : Nat) : rm36 m = idx (rr m) := (idx_rr m).symm
  unfold rule
  simp only [r']
  generalize rr _ = r; generalize rr _ = s'; generalize rr _ = a; generalize rr _ = b
  have ht : Nat.mod (Nat.div n 16) 6 = (⟨Nat.mod (Nat.div n 16) 6,Nat.mod_lt _ (by decide)⟩ : I).val := rfl
  rw [ht]
  generalize (⟨Nat.mod (Nat.div n 16) 6,Nat.mod_lt _ (by decide)⟩ : I) = k
  have dd (m : Nat) : d6 m = (⟨m % 6,Nat.mod_lt _ (by decide)⟩ : I).val := rfl
  unfold rule5
  split
  · exact s0 h
  · exact s1 h
  · exact s2 h
  · exact s3 h
  · exact s4 h
  · exact s5 h
  · exact s6 h
  · exact s7 g h
  · exact s8 g h
  · rw [dd,dd,dd]; exact s9 g h
  · rw [dd]; exact sK g h
  · exact h

def low216 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
/-- a contradiction is visible -/
def isDead (s : St) : Bool :=
  !(Nat.beq (Nat.land (Nat.land s.R s.U) low216) 0) ||
    (!(incl (Nat.land s.D ones) s.A) || !(incl (Nat.land s.F ones) s.B))
theorem dead_spec (h : Sat c s) : isDead s = false := by
  have a : Nat.beq (Nat.land (Nat.land s.R s.U) low216) 0 = true := by
    rw [Nat.beq_eq]
    apply Nat.eq_of_testBit_eq
    intro m
    rw [Nat.zero_testBit,and_tb,and_tb]
    by_cases lt : m < 216
    · have e : m = pb (kk m).val (idx (rr m)) := by
        rw [idx_rr]; unfold pb kk; show m = 36 * (m/36%6) + m%36; omega
      by_contra z
      rw [Bool.not_eq_false,Bool.and_eq_true,Bool.and_eq_true] at z
      rw [e] at z
      exact h.u _ _ z.1.2 (h.r _ _ z.1.1)
    · have : low216.testBit m = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (show low216 < 2^216 by decide) (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [this]; simp
  have sub {X Y : Nat} (g : ∀ w, X.testBit (pos w) = true → Y.testBit (pos w) = true) :
      incl (Nat.land X ones) Y = true := by
    unfold incl; rw [Nat.beq_eq]
    apply Nat.eq_of_testBit_eq
    intro m
    rw [or_tb]
    by_cases z : (Nat.land X ones).testBit m = true
    · have : ∃ w, m = pos w := by
        rw [and_tb,ones_lan,lan_testBit fun _ => by omega] at z
        simp only [Bool.and_eq_true,decide_eq_true_eq] at z
        have q : m % 12 = 0 := by
          by_contra q
          obtain ⟨j,e⟩ : ∃ j, m % 12 = j+1 := ⟨m%12-1,by omega⟩
          rw [e] at z; simp [Nat.testBit_succ] at z
        exact ⟨ofIx (m/12),by unfold pos; rw [ix_ofIx z.2.1]; omega⟩
      obtain ⟨w,rfl⟩ := this
      rw [and_tb,Bool.and_eq_true] at z
      rw [g w z.1]; simp
    · simp only [Bool.not_eq_true] at z; rw [z]; simp
  unfold isDead
  rw [a,sub fun w d => h.a w (h.d w d),sub fun w d => h.b w (h.f w d)]; rfl

/-! References to other states through a relabelling. -/
def rdn (i n : Nat) : Nat :=
  match i with
  | 0 => Nat.mod (Nat.div n 216) 6
  | 1 => Nat.mod (Nat.div n 36) 6
  | 2 => Nat.mod (Nat.div n 6) 6
  | _ => Nat.mod n 6
def gc (g : G) (j n : Nat) : Nat := Nat.mod (sig g.tab (sr g.src j) (rdn (sr g.src j) n)) 6
def gw (g : G) (n : Nat) : Nat :=
  Nat.add (Nat.mul 216 (gc g 0 n)) (Nat.add (Nat.mul 36 (gc g 1 n)) (Nat.add (Nat.mul 6 (gc g 2 n)) (gc g 3 n)))
def kdn (i j : Nat) : Nat × Bool :=
  match i, j with
  | 0,1 => (0,false) | 1,0 => (0,true)
  | 0,2 => (1,false) | 2,0 => (1,true)
  | 0,3 => (2,false) | 3,0 => (2,true)
  | 1,2 => (3,false) | 2,1 => (3,true)
  | 1,3 => (4,false) | 3,1 => (4,true)
  | 2,3 => (5,false) | _,_ => (5,true)
def gk (g : G) (m : Nat) : Nat × Bool :=
  kdn (sr g.inv (axn (tt m) false)) (sr g.inv (axn (tt m) true))
def gr (g : G) (m : Nat) : Nat :=
  spn (gk g m).2 (Nat.mod (sig g.tab (axn (tt m) false) (Nat.div (rm36 m) 6)) 6)
    (Nat.mod (sig g.tab (axn (tt m) true) (d6 (rm36 m))) 6)

def every (f : Nat → Bool) : List Nat → Bool
  | [] => true
  | n :: l => f n && every f l
theorem every_spec {f : Nat → Bool} : ∀ {l : List Nat}, every f l = true → ∀ n ∈ l, f n = true
  | [], _, n, h => by simp at h
  | a :: l, e, n, h => by
    rw [every,Bool.and_eq_true] at e
    rcases List.mem_cons.mp h with rfl | h
    · exact e.1
    · exact every_spec e.2 n h
def gmap (g : G) : List Nat → Nat
  | [] => 0
  | n :: l => Nat.lor (bit (12 * gw g n)) (gmap g l)
/-- the current state meets the relabelled requirements -/
def meetsReq (g : G) (q : Req) (s : St) : Bool :=
  every (fun n => tb s.D (12 * gw g n)) q.D && (every (fun n => tb s.F (12 * gw g n)) q.F &&
  (every (fun m => tb s.R (pb (gk g m).1 (gr g m))) q.R && (every (fun m => tb s.U (pb (gk g m).1 (gr g m))) q.U &&
  every (fun m => incl (Nat.land (Nat.land s.A ones) (rmask (gk g m).1 (gr g m))) (gmap g q.D)) q.P)))

/-- the relabelling described by valid data -/
theorem G.move {g : G} {K : List Nat} (h : g.ok K = true) : ∃ m : Move,
    (∀ j : Fin 4, (m.s j).val = sr g.src j.val) ∧ (∀ j : Fin 4, (m.t j).val = sr g.inv j.val) ∧
    (∀ i x, (m.f i x).val = sig g.tab i.val x.val) ∧
    (K ≠ [] → m.t 0 = 0 ∧ ∀ x, K.getD (m.f 0 x).val 0 = K.getD x.val 0) := by
  rw [G.ok,Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨a,b,d⟩ := h
  have a1 (j : Fin 4) : sr g.inv (sr g.src j.val) = j.val ∧ sr g.src (sr g.inv j.val) = j.val := by
    have := all4_spec a j
    simp only [Bool.and_eq_true,Nat.beq_eq] at this; exact this
  have b1 (i : Fin 4) (x : I) : sig g.tab i.val x.val < 6 ∧ ∃ z : I, sig g.tab i.val z.val = x.val := by
    have := all6'_spec (all4_spec b i) x
    rw [Bool.and_eq_true] at this
    refine ⟨Nat.lt_succ_of_le (Nat.le_of_ble_eq_true this.1),?_⟩
    have q : tb (Nat.lor (bit (sig g.tab i.val 0)) (Nat.lor (bit (sig g.tab i.val 1))
        (Nat.lor (bit (sig g.tab i.val 2)) (Nat.lor (bit (sig g.tab i.val 3)) (Nat.lor (bit (sig g.tab i.val 4))
          (bit (sig g.tab i.val 5))))))) x.val = true := this.2
    simp only [tb_eq,or_tb,bit_tb,Bool.or_eq_true,decide_eq_true_eq] at q
    rcases q with q|q|q|q|q|q
    · exact ⟨0,q⟩
    · exact ⟨1,q⟩
    · exact ⟨2,q⟩
    · exact ⟨3,q⟩
    · exact ⟨4,q⟩
    · exact ⟨5,q⟩
  have lt4 (n j : Nat) : sr n j < 4 := Nat.mod_lt _ (by decide)
  let f : Fin 4 → I → I := fun i x => ⟨sig g.tab i.val x.val,(b1 i x).1⟩
  have sur (i : Fin 4) : Function.Surjective (f i) := fun x => by
    obtain ⟨z,e⟩ := (b1 i x).2; exact ⟨z,Fin.ext e⟩
  let m : Move := {
    s := fun j => ⟨sr g.src j.val,lt4 _ _⟩
    t := fun j => ⟨sr g.inv j.val,lt4 _ _⟩
    st := fun j => Fin.ext (a1 j).2
    ts := fun j => Fin.ext (a1 j).1
    f := f
    inj := fun i => Finite.injective_iff_surjective.mpr (sur i) }
  refine ⟨m,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun ne => ?_⟩
  have k : isK K = true := by cases K; exact (ne rfl).elim; rfl
  rw [k,Bool.not_true,Bool.false_or,Bool.and_eq_true] at d
  have z : sr g.src 0 = 0 := Nat.eq_of_beq_eq_true d.1
  refine ⟨?_,fun x => Nat.eq_of_beq_eq_true (all6'_spec d.2 x)⟩
  have := (a1 0).1
  rw [show ((0:Fin 4).val) = 0 from rfl,z] at this
  exact Fin.ext this

theorem rdn_eq (i : Fin 4) (n : Nat) : rdn i.val n = (rd i (ofIx n)).val := by
  have e (n m : Nat) : Nat.div n m = n / m := rfl
  have e' (n m : Nat) : Nat.mod n m = n % m := rfl
  fin_cases i <;> simp only [rdn,rd,ofIx,pair,e,e'] <;> omega
section
variable {g : G} {m : Move} (hs : ∀ j : Fin 4, (m.s j).val = sr g.src j.val)
  (ht : ∀ j : Fin 4, (m.t j).val = sr g.inv j.val) (hf : ∀ i x, (m.f i x).val = sig g.tab i.val x.val)
include hs hf in
theorem gc_eq (j : Fin 4) (n : Nat) : gc g j.val n = (rd j (m.em (ofIx n))).val := by
  rw [m.rd_em,hf,← rdn_eq,hs]
  unfold gc
  apply Nat.mod_eq_of_lt
  rw [← hs,rdn_eq,← hf]; exact Fin.isLt _
include hs hf in
theorem gw_eq (n : Nat) : gw g n = ix (m.em (ofIx n)) := by
  have a := gc_eq hs hf 0 n; have b := gc_eq hs hf 1 n
  have c := gc_eq hs hf 2 n; have d := gc_eq hs hf 3 n
  change gc g 0 n = _ at a; change gc g 1 n = _ at b; change gc g 2 n = _ at c; change gc g 3 n = _ at d
  unfold gw; rw [a,b,c,d]
  show 216 * _ + (36 * _ + (6 * _ + _)) = 216 * _ + 36 * _ + 6 * _ + _
  simp only [rd]; ring
theorem kdn_eq : ∀ i j : Fin 4, kdn i.val j.val = ((Move.kd i j).1.val,(Move.kd i j).2) := by decide
include ht in
theorem gk_eq (n : Nat) : gk g n = ((m.km (kk n)).val,m.kf (kk n)) := by
  unfold gk Move.km Move.kf
  rw [← kdn_eq,ht,ht]; rfl
include ht hf in
theorem gr_eq (n : Nat) : gr g n = idx (m.rm (kk n) (rr n)) := by
  unfold gr Move.rm
  rw [gk_eq (m := m) ht,← spn_eq,hf,hf]
  have a : Nat.div (rm36 n) 6 = (rr n).1.val := by
    show n % 36 / 6 = (pair (n%36)).1.val; simp only [pair]; omega
  have b : d6 (rm36 n) = (rr n).2.val := by
    show n % 36 % 6 = (pair (n%36)).2.val; simp only [pair]
  have q1 : sig g.tab (axn (tt n) false) (rr n).1.val < 6 := by
    have := hf (ax (kk n) false) (rr n).1; change _ = sig g.tab (axn (tt n) false) _ at this
    rw [← this]; exact Fin.isLt _
  have q2 : sig g.tab (axn (tt n) true) (rr n).2.val < 6 := by
    have := hf (ax (kk n) true) (rr n).2; change _ = sig g.tab (axn (tt n) true) _ at this
    rw [← this]; exact Fin.isLt _
  rw [a,b]
  show spn _ (sig g.tab (axn (tt n) false) _ % 6) (sig g.tab (axn (tt n) true) _ % 6) = _
  rw [Nat.mod_eq_of_lt q1,Nat.mod_eq_of_lt q2]; rfl
end
theorem gmap_spec {g : G} {m : Move} (hs : ∀ j : Fin 4, (m.s j).val = sr g.src j.val)
    (hf : ∀ i x, (m.f i x).val = sig g.tab i.val x.val) : ∀ {l : List Nat} {w : W},
    (gmap g l).testBit (pos w) = true → ∃ n ∈ l, m.em (ofIx n) = w
  | [], w, h => by simp [gmap] at h
  | n :: l, w, h => by
    rw [gmap,or_tb,Bool.or_eq_true] at h
    rcases h with h | h
    · rw [gw_eq hs hf] at h; exact ⟨n,List.mem_cons_self,bit_pos h⟩
    · obtain ⟨a,i,e⟩ := gmap_spec hs hf h
      exact ⟨a,List.mem_cons_of_mem _ i,e⟩

theorem sat_ref {g : G} {q : Req} (d : Dead p q) (ok : g.ok p.K = true) (e : meetsReq g q s = true)
    (gd : Good p c) (h : Sat c s) : False := by
  obtain ⟨m,hs,ht,hf,hK⟩ := G.move ok
  simp only [meetsReq,Bool.and_eq_true] at e
  obtain ⟨e1,e2,e3,e4,e5⟩ := e
  have ps (n : Nat) : 12 * gw g n = pos (m.em (ofIx n)) := by rw [gw_eq hs hf]; rfl
  have pl (n : Nat) : pb (gk g n).1 (gr g n) = pb (m.km (kk n)).val (idx (m.rm (kk n) (rr n))) := by
    rw [gk_eq (m := m) ht,gr_eq ht hf]
  refine d (m.pull c) (m.pull_good gd hK) ⟨fun n i => ?_,fun n i => ?_,fun n i => ?_,fun n i => ?_,
    fun n i w a r => ?_⟩
  · have := every_spec e1 n i
    rw [tb_eq,ps] at this; exact h.d _ this
  · have := every_spec e2 n i
    rw [tb_eq,ps] at this; exact h.f _ this
  · have := every_spec e3 n i
    rw [tb_eq,pl] at this; exact m.pull_hole.mpr (h.r _ _ this)
  · have := every_spec e4 n i
    rw [tb_eq,pl] at this; exact fun z => h.u _ _ this (m.pull_hole.mp z)
  · have := every_spec e5 n i
    rw [gk_eq (m := m) ht,gr_eq ht hf] at this
    have bitw : (Nat.land (Nat.land s.A ones) (rmask (m.km (kk n)).val (idx (m.rm (kk n) (rr n))))).testBit
        (pos (m.em w)) = true := by
      rw [and_tb,and_tb,h.a _ (m.pull_res.mp r),ones_lan,lan_pos fun _ => by omega]
      have := (m.row_iff (kk n) (rr n) w).mp a
      have s := slot_pr (m.km (kk n)) (m.em w)
      rw [this] at s
      rw [← s]
      have t := row_tb (k := m.km (kk n)) (r := (0,0)) (c := pr (op (m.km (kk n))) (m.em w)) (X := cp (m.km (kk n)).val)
      show (true && true && ((cp _) <<< (ro _ _)).testBit _) = true
      rw [Nat.testBit_shiftLeft,pos_slot,Nat.add_sub_cancel_left,cp_co]
      simp
    obtain ⟨a,i,e⟩ := gmap_spec hs hf (incl_tb this bitw)
    exact ⟨a,i,m.em_inj e⟩

/-! Certificates. -/
inductive Cert where
  | dead : Cert
  | st : Nat → Cert → Cert
  | lp : Bool → Nat → Nat → Nat → Cert → Cert
  | sD : Nat → Cert → Cert → Cert
  | sF : Nat → Cert → Cert → Cert
  | ref : Nat → Nat → Nat → Nat → Cert
def refOK (K : List Nat) (s : St) (g : G) : Option Req → Bool
  | none => false
  | some q => g.ok K && meetsReq g q s
def run (p : Par) (qs : List Req) : Cert → St → Bool
  | .dead, s => isDead s
  | .st n k, s => run p qs k (rule p n s)
  | .lp m α β y k, s => run p qs k (lpr p m α β y s)
  | .sD n a b, s => run p qs a (learnD (wm n) s) && run p qs b (dropA (wm n) s)
  | .sF n a b, s => run p qs a (learnF (wm n) s) && run p qs b (dropB (wm n) s)
  | .ref j a b d, s => refOK p.K s ⟨a,b,d⟩ (qs[j]?)
theorem run_sound {qs : List Req} (hq : ∀ q ∈ qs, Dead p q) (g : Good p c) :
    ∀ (C : Cert) (s : St), Sat c s → run p qs C s = true → False
  | .dead, s, h, e => by rw [run,dead_spec h] at e; exact Bool.noConfusion e
  | .st n k, s, h, e => run_sound hq g k _ (sat_rule n g h) e
  | .lp m α β y k, s, h, e => run_sound hq g k _ (slp g h) e
  | .sD n a b, s, h, e => by
    rw [run,Bool.and_eq_true,show wm n = ix (ofIx n) from (ix_mod n).symm] at e
    by_cases r : c.res (ofIx n)
    · exact run_sound hq g a _ (sat_learnD h r) e.1
    · exact run_sound hq g b _ (sat_dropA h r) e.2
  | .sF n a b, s, h, e => by
    rw [run,Bool.and_eq_true,show wm n = ix (ofIx n) from (ix_mod n).symm] at e
    by_cases r : c.full (ofIx n)
    · exact run_sound hq g a _ (sat_learnF h r) e.1
    · exact run_sound hq g b _ (sat_dropB h r) e.2
  | .ref j a b d, s, h, e => by
    rw [run] at e
    cases z : qs[j]? with
    | none => rw [z] at e; exact Bool.noConfusion e
    | some q =>
      rw [z] at e
      change (_ && _) = true at e
      rw [Bool.and_eq_true] at e
      exact sat_ref (hq q (List.mem_of_getElem? z)) e.1 e.2 g h
theorem node {qs : List Req} {q : Req} (C : Cert) (hq : ∀ q ∈ qs, Dead p q)
    (e : run p qs C (init q) = true) : Dead p q := fun _ g h =>
  run_sound hq g C _ (sat_init h) e
#print axioms node
end
end D.L41
