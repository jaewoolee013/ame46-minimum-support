import Digit41
open Finset
namespace D.L41
set_option Elab.async false
set_option maxRecDepth 20000
noncomputable section
open Classical
variable {p : Par} {c : Conf} {s : St} {k : I} {r t a b : P} {w v : W} {x y : I}

/-! Weighted row inequality, evaluated on lanes. -/
def fold (f : Nat → Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | r :: l, acc => fold f l (Nat.add acc (f r))
theorem fold_eq (f : Nat → Nat) : ∀ l acc, fold f l acc = acc + (l.map f).sum
  | [], _ => rfl
  | r :: l, acc => by
    rw [fold,fold_eq f l,List.map_cons,List.sum_cons]; exact Nat.add_assoc _ _ _
def ysum (y : Nat) : Nat :=
  dsum (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.land (n0 y) k0) (Nat.land (n1 y) k1)) (Nat.land (n2 y) k2))
    (Nat.land (n3 y) k3)) (Nat.land (n4 y) k4)) (Nat.land (n5 y) k5))
theorem six_sum (f : Nat → Nat) : (([0,1,2,3,4,5] : List Nat).map f).sum = ∑ k : I, f k.val := by
  have e : ([0,1,2,3,4,5] : List Nat) = (List.finRange 6).map Fin.val := by decide
  rw [e,List.map_map]; rfl
theorem six_add (f : I → Nat) : f 0 + f 1 + f 2 + f 3 + f 4 + f 5 = ∑ k : I, f k := by
  have u : (univ : Finset I) = {0,1,2,3,4,5} := rfl
  rw [u,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
    sum_insert (by decide),sum_insert (by decide),sum_singleton]
  simp only [add_assoc]
theorem dl_all (k : I) (y : Nat) : ∑ w, dl y k w = ∑ r : P, dg y k r := by
  have := dl_sum k y fun _ => 1
  simpa using this
theorem ysum_eq (y : Nat) : ysum y = ∑ k : I, ∑ r : P, dg y k r := by
  have e : ysum y = dsum (lan (dl y 0) + lan (dl y 1) + lan (dl y 2) + lan (dl y 3) + lan (dl y 4) + lan (dl y 5)) := by
    rw [← spread_lan,← spread_lan,← spread_lan,← spread_lan,← spread_lan,← spread_lan]; rfl
  have le (k : I) (w : W) : dl y k w ≤ 255 := by
    unfold dl; have := dg_lt y k (pr k w); split <;> omega
  have tot (k : I) : ∑ w, dl y k w ≤ 9180 := by
    rw [dl_all]
    have : ∑ r : P, dg y k r ≤ ∑ _r : P, 255 := sum_le_sum fun r _ => by have := dg_lt y k r; omega
    simpa using this
  rw [e]; simp only [lan_add]
  rw [dsum_spec (fun w => by have := le 0 w; have := le 1 w; have := le 2 w; have := le 3 w; have := le 4 w; have := le 5 w; omega)
    (by
      simp only [sum_add_distrib]
      have := tot 0; have := tot 1; have := tot 2; have := tot 3; have := tot 4; have := tot 5
      unfold big; omega)]
  simp only [sum_add_distrib,dl_all]
  exact six_add fun k => ∑ r : P, dg y k r

/-- total weight of the six rows through a word -/
def wt (y : Nat) (w : W) : Nat := ∑ k : I, dg y k (pr k w)
theorem wt_lt (y : Nat) (w : W) : wt y w ≤ 1530 := by
  have : wt y w ≤ ∑ _k : I, 255 := sum_le_sum fun k _ => by have := dg_lt y k (pr k w); omega
  simpa using this
def val (y : Nat) : Nat :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.land (n0 y) k0) c0) (Nat.mul (Nat.land (n1 y) k1) c1))
    (Nat.mul (Nat.land (n2 y) k2) c2)) (Nat.mul (Nat.land (n3 y) k3) c3)) (Nat.mul (Nat.land (n4 y) k4) c4))
    (Nat.mul (Nat.land (n5 y) k5) c5)
theorem val_eq (y : Nat) : val y = lan (wt y) := by
  have e : val y = ∑ k : I, spread k.val y * cp k.val := by
    rw [← six_add fun k => spread k.val y * cp k.val]
    simp only [← cc_eq]; rfl
  rw [e,lan_sum]
  simp only [wt,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [spread_eq,cp_sum,sum_slot k,sum_mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun c _ => ?_
  rw [pr_slot,pos_slot,Nat.pow_add]; ring

/-- lanes where the value is at most the threshold (offset 2048) or below it (offset 2047) -/
def under (thr off V : Nat) : Nat :=
  Nat.shiftRight (Nat.sub (Nat.add thr (Nat.mul off ones)) V) 11
theorem under_spec {f g : W → Nat} {off : Nat} (hf : ∀ w, f w < 2048) (ho : off ≤ 2048)
    (hg : ∀ w, g w ≤ off) (h : (under (lan f) off (lan g)).testBit (pos w) = true) :
    g w + 2048 ≤ f w + off := by
  have e : lan f + off * ones - lan g = lan fun w => f w + off - g w := by
    rw [ones_lan,lan_mul,lan_add]
    apply Nat.sub_eq_of_eq_add
    rw [lan_add]
    congr 1; funext w
    have := hg w; omega
  change ((lan f + off * ones - lan g) >>> 11).testBit (pos w) = true at h
  rw [e,Nat.testBit_shiftRight,Nat.add_comm 11,
    lan_at (fun w => by have := hf w; omega) w (by omega)] at h
  have := hg w
  by_contra n
  rw [Nat.testBit_lt_two_pow (show f w + off - g w < 2^11 by omega)] at h
  exact Bool.noConfusion h

def flat (n : Nat) : Nat := Nat.mul n ones
theorem flat_eq (n : Nat) : flat n = lan fun _ => n := by
  show n * ones = _
  rw [ones_lan,lan_mul]; simp
def layer (x : Nat) : Nat := Nat.shiftLeft ones216 (Nat.mul 2592 x)
theorem layer_eq (x : I) : layer x.val = lan fun w => if w.1.1 = x then 1 else 0 := by
  rw [lan_sum]; revert x; decide +kernel
theorem brec (a b : Nat) (h : Bool) : @Bool.rec (fun _ => Nat) a b h = bif h then b else a := by
  cases h <;> rfl
theorem six_nat (a b c d e f : Nat) : Nat.add (Nat.add (Nat.add (Nat.add (Nat.add a b) c) d) e) f =
    a+b+c+d+e+f := rfl
def nb (β : Nat) : Nat := Nat.mul β mb
def bd (β x : Nat) : Nat := Nat.mod (Nat.shiftRight (nb β) (Nat.mul 2592 x)) 2048
def thrB (K : List Nat) (β : Nat) : Nat :=
  @Bool.rec (fun _ => Nat) (flat (bd β 0)) (Nat.mul (Nat.land (nb β) kb) ones216) (isK K)
theorem kb_sum (β : Nat) : Nat.land (nb β) kb = ∑ x : I, bd β x.val * 2^(2592*x.val) := by
  show nb β &&& kb = _
  rw [kb_lan,show (2047:Nat) = 2^11-1 from rfl,land_lan _ 11 (by omega) (fun w => ix w % 216 = 0),lan_sum,Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  have z (b : I) (q : P) (h : ix ((x,b),q) % 216 = 0) : b = 0 ∧ q = (0,0) := by
    rcases q with ⟨c,d⟩
    simp only [ix] at h
    refine ⟨Fin.ext ?_,Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
    · show b.val = 0; omega
    · show c.val = 0; omega
    · show d.val = 0; omega
  rw [sum_eq_single 0,sum_eq_single (0,0)]
  · have e : ix ((x,0),(0,0)) = 216 * x.val := by simp [ix]
    have q : pos ((x,0),(0,0)) = 2592 * x.val := by unfold pos; rw [e]; omega
    rw [if_pos (by rw [e]; omega),q]; rfl
  · intro q _ n; rw [if_neg fun h => n (z _ _ h).2,Nat.zero_mul]
  · intro h; exact (h (mem_univ _)).elim
  · intro b _ n
    refine sum_eq_zero fun q _ => ?_
    rw [if_neg fun h => n (z _ _ h).1,Nat.zero_mul]
  · intro h; exact (h (mem_univ _)).elim
def bw (K : List Nat) (β : Nat) (w : W) : Nat := bif isK K then bd β w.1.1.val else bd β 0
theorem bd_lt (β x : Nat) : bd β x < 2048 := Nat.mod_lt _ (by omega)
theorem bw_lt (K : List Nat) (β : Nat) (w : W) : bw K β w < 2048 := by
  unfold bw; cases isK K
  · rw [cond_false]; exact bd_lt _ _
  · rw [cond_true]; exact bd_lt _ _
theorem lay_sum (o : Nat) (b : Nat → Nat)
    (h : ∀ x : I, Nat.shiftLeft o (Nat.mul 2592 x.val) = lan fun w => if w.1.1 = x then 1 else 0) :
    (∑ x : I, b x.val * 2^(2592*x.val)) * o = lan fun w => b w.1.1.val := by
  rw [sum_mul,lan_sum]
  have e (x : I) : b x.val * 2^(2592*x.val) * o =
      ∑ w : W, (if w.1.1 = x then b x.val else 0) * 2^pos w := by
    have : b x.val * 2^(2592*x.val) * o = b x.val * Nat.shiftLeft o (Nat.mul 2592 x.val) := by
      show _ = _ * (o <<< (2592 * x.val)); rw [Nat.shiftLeft_eq]; ring
    rw [this,h,lan_mul,lan_sum]
    exact sum_congr rfl fun w _ => by split <;> simp
  rw [sum_congr rfl fun x _ => e x,sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [← sum_mul,sum_ite_eq]; simp
theorem bw_f {K : List Nat} (h : isK K = false) (β : Nat) : bw K β = fun _ => bd β 0 := by
  funext w; rw [bw,h,cond_false]
theorem bw_t {K : List Nat} (h : isK K = true) (β : Nat) : bw K β = fun w => bd β w.1.1.val := by
  funext w; rw [bw,h,cond_true]
theorem thrB_eq (K : List Nat) (β : Nat) : thrB K β = lan (bw K β) := by
  rw [thrB,brec]
  cases h : isK K
  · rw [cond_false,flat_eq,bw_f h]
  · rw [cond_true,kb_sum,bw_t h]
    exact lay_sum ones216 (bd β) layer_eq

/-- number of full words weighted by their threshold -/
def pkK (K : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.add a (Nat.mul 16 ih)) K
/-- profile entry, read from one packed number -/
def gd (K : List Nat) (x : Nat) : Nat := Nat.mod (Nat.shiftRight (pkK K) (Nat.mul 4 x)) 16
theorem gd_list : ∀ (K : List Nat) (x : Nat), (∀ i, i ≤ x → K.getD i 0 < 16) → gd K x = K.getD x 0
  | [], x, _ => by show (0 >>> _) % 16 = _; simp
  | a :: K, 0, h => by
    have := h 0 (Nat.le_refl _)
    simp only [List.getD_cons_zero] at this
    show ((a + 16 * pkK K) >>> 0) % 16 = a
    rw [Nat.shiftRight_zero]; omega
  | a :: K, x+1, h => by
    have z := h 0 (by omega)
    simp only [List.getD_cons_zero] at z
    have q := gd_list K x fun i l => by have := h (i+1) (by omega); simpa using this
    rw [List.getD_cons_succ,← q]
    show ((a + 16 * pkK K) >>> (4*(x+1))) % 16 = (pkK K >>> (4*x)) % 16
    rw [show 4*(x+1) = 4 + 4*x by omega,Nat.shiftRight_add]
    congr 2
    rw [Nat.shiftRight_eq_div_pow]; omega
theorem gd_eq (g : Good p c) (ne : p.K ≠ []) (x : I) : gd p.K x.val = p.K.getD x.val 0 :=
  gd_list _ _ fun i l => by have := g.K ne ⟨i,by omega⟩; dsimp only at this; omega
def cf (p : Par) (β x : Nat) : Nat := Nat.mul (bd β x) (Nat.sub 6 (gd p.K x))
def capF (p : Par) (β : Nat) : Nat :=
  @Bool.rec (fun _ => Nat) (Nat.mul (bd β 0) (Nat.sub 36 p.q))
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (cf p β 0) (cf p β 1)) (cf p β 2)) (cf p β 3)) (cf p β 4)) (cf p β 5))
    (isK p.K)
theorem cap_sum (g : Good p c) (ne : p.K ≠ []) (b : Nat → Nat) :
    ∑ w ∈ univ.filter (fun w => c.full w), b (rd 0 w).val =
      ∑ x : I, Nat.mul (b x.val) (Nat.sub 6 (p.K.getD x.val 0)) := by
  have e : ∀ w ∈ univ.filter (fun w => c.full w), b (rd 0 w).val =
      ∑ x : I, if rd 0 w = x then b x.val else 0 := fun w _ => by
    rw [sum_ite_eq]; simp
  rw [sum_congr rfl e,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter,filter_filter,sum_const,smul_eq_mul,mul_comm,Nat.mul_eq,Nat.sub_eq]
  congr 1
  have := g.K ne x
  change (univ.filter fun w => c.full w ∧ rd 0 w = x).card + _ = 6 at this
  omega
theorem cap_flat (g : Good p c) (b : Nat) :
    ∑ _w ∈ univ.filter (fun w => c.full w), b = Nat.mul b (Nat.sub 36 p.q) := by
  have := g.nf
  rw [sum_const,smul_eq_mul,mul_comm,Nat.mul_eq,Nat.sub_eq]; congr 1; omega
theorem capF_eq (g : Good p c) (β : Nat) :
    ∑ w ∈ univ.filter (fun w => c.full w), bw p.K β w = capF p β := by
  rw [capF,brec]
  cases h : isK p.K
  · rw [cond_false,bw_f h]; exact cap_flat g _
  · have ne : p.K ≠ [] := by intro z; rw [z] at h; exact Bool.noConfusion h
    rw [cond_true,six_nat,bw_t h]
    refine (cap_sum g ne (bd β)).trans (Eq.trans ?_ (six_add fun x => cf p β x.val).symm)
    exact sum_congr rfl fun x _ => by rw [cf,gd_eq g ne]

/-- the averaging step -/
theorem weigh {m : W → ℝ} (h : ∀ k r, 1 ≤ ∑ d, m (slot k r d)) (y : Nat) :
    (ysum y : ℝ) ≤ ∑ w, m w * wt y w := by
  rw [ysum_eq]
  have e : ∑ w, m w * (wt y w : ℝ) = ∑ k : I, ∑ r : P, (dg y k r : ℝ) * ∑ d, m (slot k r d) := by
    simp only [wt,Nat.cast_sum,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_slot k]
    refine sum_congr rfl fun r _ => sum_congr rfl fun d _ => ?_
    rw [pr_slot]; ring
  rw [e]; push_cast
  refine sum_le_sum fun k _ => sum_le_sum fun r _ => ?_
  have := h k r
  have : (0:ℝ) ≤ dg y k r := Nat.cast_nonneg _
  nlinarith

theorem squeeze {m g : W → ℝ} {Y T : ℝ} (a : Y ≤ ∑ w, m w) (b : ∀ w, m w ≤ g w) (d : ∑ w, g w ≤ T) :
    Y ≤ T ∧ (Y = T → ∀ w, m w = g w) := by
  have le := sum_le_sum fun w (_ : w ∈ univ) => b w
  refine ⟨by linarith,fun e w => ?_⟩
  exact (sum_eq_sum_iff_of_le fun w _ => b w).mp (by linarith) w (mem_univ w)

def dead : St := ⟨0,0,1,1,1,1⟩
/-- compare the available total `T` with the needed total `Y` -/
def settle (T Y A' B' : Nat) (s : St) : St :=
  bif Nat.blt T Y then dead
  else bif Nat.beq T Y then { s with A := minus s.A A', B := minus s.B B' } else s
def room (p : Par) (mode : Bool) (al V D : Nat) : Nat :=
  bif mode then Nat.add (Nat.mul al (Nat.sub p.X (dsum (Nat.land D ones))))
    (dsum (Nat.land (Nat.mul (Nat.land D ones) 4095) V))
  else Nat.mul (Nat.mul 2 al) p.q
/-- weighted rows against the known totals -/
def lpr (p : Par) (mode : Bool) (α β y : Nat) (s : St) : St :=
  if incl (bif mode then minus s.A s.D else s.A) (under (flat (Nat.mod α 2048)) 2048 (val y)) &&
      incl s.B (under (thrB p.K β) 2048 (val y)) then
    settle (Nat.add (room p mode (Nat.mod α 2048) (val y) s.D) (Nat.mul 2 (capF p β)))
      (Nat.mul 2 (ysum y))
      (bif mode then minus (under (flat (Nat.mod α 2048)) 2047 (val y)) s.D
        else under (flat (Nat.mod α 2048)) 2047 (val y))
      (under (thrB p.K β) 2047 (val y)) s
  else s

theorem res_mass (g : Good p c) : ∑ w ∈ univ.filter (fun w => c.res w), c.m w = p.q := by
  have tot : ∑ w, c.m w = 36 := by
    rw [sum_slot 0]; simp only [c.unit,sum_const,smul_eq_mul]; norm_num [card_univ]
  have split : ∑ w, c.m w = ∑ w ∈ univ.filter (fun w => c.res w), c.m w +
      ∑ w ∈ univ.filter (fun w => c.full w), c.m w := by
    rw [sum_filter,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    by_cases f : c.full w
    · have : ¬ c.res w := fun r => r.2 f
      simp [f,this]
    · by_cases r : c.res w
      · simp [f,r]
      · have : c.m w = 0 := by
          by_contra z; exact r ⟨z,f⟩
        simp [f,r,this]
  have fulls : ∑ w ∈ univ.filter (fun w => c.full w), c.m w = (univ.filter fun w => c.full w).card := by
    have e : ∀ w ∈ univ.filter (fun w => c.full w), c.m w = 1 := fun w m => (mem_filter.mp m).2
    rw [sum_congr rfl e,sum_const]; simp
  have := g.nf
  have : ((univ.filter fun w => c.full w).card : ℝ) + p.q = 36 := by exact_mod_cast this
  linarith

/-- half weight on every residual word -/
def hw (c : Conf) (w : W) : ℝ := if c.full w then 1 else if c.res w then 1/2 else 0
theorem hw_row (c : Conf) (k : I) (r : P) : 1 ≤ ∑ d, hw c (slot k r d) := by
  have nn : ∀ d, 0 ≤ hw c (slot k r d) := fun d => by unfold hw; split_ifs <;> norm_num
  by_cases h : c.hole k r
  · obtain ⟨a,b,ne,f,g⟩ := two_res h
    have le : ∑ d ∈ ({a,b} : Finset P), hw c (slot k r d) ≤ ∑ d, hw c (slot k r d) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => nn _
    rw [sum_insert (by simp [ne]),sum_singleton] at le
    have e1 : hw c (slot k r a) = 1/2 := by unfold hw; rw [if_neg (show ¬ c.full _ from f.2),if_pos f]
    have e2 : hw c (slot k r b) = 1/2 := by unfold hw; rw [if_neg (show ¬ c.full _ from g.2),if_pos g]
    rw [e1,e2] at le; linarith
  · have : ∃ d, c.full (slot k r d) := by
      by_contra z; exact h (hole_of z)
    obtain ⟨d,f⟩ := this
    have le := single_le_sum (fun d _ => nn d) (mem_univ d)
    have e : hw c (slot k r d) = 1 := by unfold hw; rw [if_pos f]
    rw [e] at le; exact le

variable {al β y : Nat} {f : W → ℕ}
/-- per-word bound by masses -/
theorem bound0 (g : Good p c) (hA : ∀ w, c.res w → wt y w ≤ al) (hB : ∀ w, c.full w → wt y w ≤ f w)
    (hf : ∑ w ∈ univ.filter (fun w => c.full w), f w = β) :
    ysum y ≤ al * p.q + β ∧ (ysum y = al * p.q + β →
      (∀ w, c.res w → wt y w = al) ∧ ∀ w, c.full w → wt y w = f w) := by
  let b : W → ℝ := fun w => (if c.res w then c.m w * al else 0) + if c.full w then (f w : ℝ) else 0
  have tot : ∑ w, b w = al * p.q + β := by
    unfold b
    rw [sum_add_distrib,← sum_filter,← sum_filter,← sum_mul,res_mass g,← hf]; push_cast; ring
  have pt : ∀ w, c.m w * wt y w ≤ b w := fun w => by
    unfold b
    by_cases h : c.full w
    · have n : ¬ c.res w := fun r => r.2 h
      have h' : c.m w = 1 := h
      rw [if_neg n,if_pos h,h',one_mul,zero_add]; exact_mod_cast hB w h
    · by_cases r : c.res w
      · rw [if_pos r,if_neg h,add_zero]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hA w r) (c.nn w)
      · have : c.m w = 0 := by by_contra n; exact r ⟨n,h⟩
        rw [if_neg r,if_neg h,this]; simp
  have z := squeeze (weigh (fun k r => (c.unit k r).ge) y) pt tot.le
  refine ⟨by exact_mod_cast z.1,fun e => ?_⟩
  have q := z.2 (by exact_mod_cast e)
  refine ⟨fun w r => ?_,fun w h => ?_⟩
  · have := q w
    unfold b at this
    rw [if_pos r,if_neg (show ¬ c.full w from r.2),add_zero] at this
    exact_mod_cast mul_left_cancel₀ r.1 this
  · have := q w
    have n : ¬ c.res w := fun r => r.2 h
    have h' : c.m w = 1 := h
    unfold b at this
    rw [if_neg n,if_pos h,h',one_mul,zero_add] at this; exact_mod_cast this

/-- per-word bound by counting, with some residual words known -/
theorem bound1 (g : Good p c) (S : Finset W) (hS : ∀ w ∈ S, c.res w)
    (hA : ∀ w, c.res w → w ∉ S → wt y w ≤ al) (hB : ∀ w, c.full w → wt y w ≤ f w)
    (hf : ∑ w ∈ univ.filter (fun w => c.full w), f w = β) :
    2 * ysum y ≤ al * (p.X - S.card) + ∑ w ∈ S, wt y w + 2 * β ∧
    (2 * ysum y = al * (p.X - S.card) + ∑ w ∈ S, wt y w + 2 * β →
      (∀ w, c.res w → w ∉ S → wt y w = al) ∧ ∀ w, c.full w → wt y w = f w) := by
  let b : W → ℝ := fun w => (if c.res w ∧ w ∉ S then (al:ℝ)/2 else 0) +
    (if w ∈ S then (wt y w : ℝ)/2 else 0) + if c.full w then (f w : ℝ) else 0
  have sub : S ⊆ univ.filter fun w => c.res w := fun w m => mem_filter.mpr ⟨mem_univ _,hS w m⟩
  have rest : (univ.filter fun w => c.res w ∧ w ∉ S).card + S.card = (univ.filter fun w => c.res w).card := by
    rw [← card_sdiff_add_card_eq_card sub]; congr 2; ext w; simp
  have few := g.nr
  have tot : 2 * ∑ w, b w ≤ al * ((p.X - S.card : ℕ) : ℝ) + ∑ w ∈ S, (wt y w : ℝ) + 2 * β := by
    unfold b
    rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter,← hf,sum_const]
    have e : (univ.filter fun w => w ∈ S) = S := by ext; simp
    rw [e,← sum_div]
    have : ((univ.filter fun w => c.res w ∧ w ∉ S).card : ℝ) ≤ ((p.X - S.card : ℕ) : ℝ) := by
      exact_mod_cast (show _ ≤ p.X - S.card by omega)
    have pos : (0:ℝ) ≤ al := Nat.cast_nonneg _
    push_cast
    rw [nsmul_eq_mul]
    nlinarith
  have pt : ∀ w, hw c w * wt y w ≤ b w := fun w => by
    unfold b hw
    by_cases h : c.full w
    · have n : ¬ c.res w := fun r => r.2 h
      have m : w ∉ S := fun m => n (hS w m)
      rw [if_pos h,if_neg (fun z => n z.1),if_neg m,if_pos h,one_mul,zero_add,zero_add]
      exact_mod_cast hB w h
    · rw [if_neg h,if_neg h,add_zero]
      by_cases r : c.res w
      · rw [if_pos r]
        by_cases m : w ∈ S
        · rw [if_neg (fun z => z.2 m),if_pos m,zero_add]; exact le_of_eq (by ring)
        · rw [if_pos ⟨r,m⟩,if_neg m,add_zero]
          have : (wt y w : ℝ) ≤ al := by exact_mod_cast hA w r m
          linarith
      · have m : w ∉ S := fun m => r (hS w m)
        rw [if_neg r,if_neg (fun z => r z.1),if_neg m]; simp
  have z := squeeze (weigh (hw_row c) y) pt
    (show ∑ w, b w ≤ (al * ((p.X - S.card : ℕ) : ℝ) + ∑ w ∈ S, (wt y w : ℝ) + 2 * β)/2 by linarith)
  constructor
  · have := z.1
    have : (2:ℝ) * ysum y ≤ al * ((p.X - S.card : ℕ) : ℝ) + ∑ w ∈ S, (wt y w : ℝ) + 2 * β := by linarith
    exact_mod_cast this
  intro e
  have e' : (2:ℝ) * ysum y = al * ((p.X - S.card : ℕ) : ℝ) + ∑ w ∈ S, (wt y w : ℝ) + 2 * β := by
    exact_mod_cast e
  have q := z.2 (by linarith)
  refine ⟨fun w r m => ?_,fun w h => ?_⟩
  · have := q w
    unfold b hw at this
    have nf : ¬ c.full w := r.2
    rw [if_neg nf,if_pos r,if_pos ⟨r,m⟩,if_neg m,if_neg nf,add_zero,add_zero] at this
    have : (wt y w : ℝ) = al := by linarith
    exact_mod_cast this
  · have := q w
    have n : ¬ c.res w := fun r => r.2 h
    have m : w ∉ S := fun m => n (hS w m)
    unfold b hw at this
    rw [if_pos h,if_neg (fun z => n z.1),if_neg m,if_pos h,one_mul,zero_add,zero_add] at this
    exact_mod_cast this
#print axioms bound1
end
end D.L41
