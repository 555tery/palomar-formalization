module

public import Erdos160.PhaseBudget
/-!
# Termination and correctness of a multilevel phase

A local policy performs one sift, then either returns a narrow pair,
restarts on a high-energy side, or proposes a wide level s and a second
sift. The policy need only meet its second-sift commitments if the
pre-sift moment is at least one: this module proves that precondition
without appealing to the new pair. Neither phase termination nor a
bound on the sum of the levels is assumed of the policy.
-/

@[expose] public section

namespace Erdos160.Phase

open Real

variable {X Y : Type*}

/-- X is a current ordered pair, Y is the witness for a narrow exit. -/
inductive Decision (X Y : Type*) where
  | narrow (y : Y)
  | restart (x : X)
  | grow (s : ℕ) (x : X)

/-- Absolute buffer index i and sum of levels σ within this phase. -/
structure Cursor (X : Type*) where
  i : ℕ
  σ : ℕ
  x : X

/-- Left: restart, right: output to the sampling step. -/
abbrev Output (X Y : Type*) := ℕ × ℕ × (X ⊕ Y)

/-- Executable control flow given any decision function. There are at most
`fuel` expansions; the last call can still return a normal exit. -/
def run (choose : Cursor X → Decision X Y) : ℕ → Cursor X → Option (Output X Y)
  | 0, c =>
    match choose c with
    | .narrow y => some (c.i, c.σ, .inr y)
    | .restart x => some (c.i, c.σ, .inl x)
    | .grow _ _ => none
  | fuel+1, c =>
    match choose c with
    | .narrow y => some (c.i, c.σ, .inr y)
    | .restart x => some (c.i, c.σ, .inl x)
    | .grow s x => run choose fuel ⟨c.i+1,c.σ+s,x⟩

/-- All constraints are inequalities on the *entry* data alone. -/
structure Parameters where
  q : ℕ
  v : ℝ
  w : ℝ
  F : ℝ
  energy : ℝ
  first : ℕ
  fuel : ℕ
  hq : (30000:ℝ) ≤ q
  hv : 0 < v
  hw : 0 ≤ w
  hsmall : w ≤ v / 8
  hstart : 21/20 ≤ energy
  hcap : 4*F / v ≤ (q:ℝ)/20000
  hwide : F+2*w ≤ v*((q:ℝ)/1000)
  hfuel : 4*F / v ≤ (fuel:ℝ)

structure Data (X Y : Type*) where
  legal : ℕ → X → Prop
  upper : X → ℝ
  lower : X → ℝ
  mean : X → ℝ
  ordered : ∀ i x, legal i x → 0 ≤ lower x ∧ lower x ≤ upper x
  ready : ℕ → ℝ → Y → Prop

noncomputable section

def Parameters.floor (p : Parameters) (σ : ℕ) : ℝ :=
  p.energy * exp (-100 * σ / p.q)

def Parameters.pre (p : Parameters) (σ s : ℕ) : ℝ :=
  exp (-(s:ℝ) / p.q) * (1 - 30/(p.q:ℝ)) * p.floor σ

structure Inv (D : Data X Y) (p : Parameters) (c : Cursor X) : Prop where
  legal : D.legal c.i c.x
  before : p.first ≤ c.i
  index : c.i ≤ p.first+c.σ
  total : D.upper c.x + D.lower c.x ≤ 2*p.F-p.v*c.σ/2
  high : D.upper c.x ≤ p.F+p.w
  mean : p.floor c.σ ≤ D.mean c.x

/-- The callback's local contract. For a wide level the two numerical costs
a,b are recorded *before* reordering the new pair. -/
def Step (D : Data X Y) (p : Parameters) (c : Cursor X) : Decision X Y → Prop
  | .narrow y => D.ready c.i (p.floor c.σ) y
  | .restart x => D.legal c.i x ∧ D.upper x ≤ D.upper c.x + p.w ∧
      8 * p.floor c.σ < D.mean x
  | .grow s x =>
      1 ≤ s ∧ s ≤ p.q ∧ p.v*s ≤ D.upper c.x+p.w ∧
      (1 ≤ p.pre c.σ s →
        D.legal (c.i+1) x ∧ (1 - 4/(p.q:ℝ)) * p.pre c.σ s ≤ D.mean x ∧
        ∃ a b : ℝ, a ≤ D.upper c.x - p.v*s + p.w ∧ b ≤ D.lower c.x+p.w ∧
          D.upper x = max a b ∧ D.lower x = min a b)

/-- A phase never exceeds the initial cost budget and either stops
at ≥99.5% of its entry mean or restarts with a fourfold increase. -/
def Result (D : Data X Y) (p : Parameters) (o : Output X Y) : Prop :=
  p.first ≤ o.1 ∧ o.1 ≤ p.first+o.2.1 ∧ (o.2.1:ℝ) ≤ 4*p.F/p.v ∧
  (o.2.1:ℝ) ≤ (p.q:ℝ)/20000 ∧ o.2.1 ≤ p.fuel ∧
  (199/200)*p.energy ≤ p.floor o.2.1 ∧
  match o.2.2 with
  | .inl x => D.legal o.1 x ∧ D.upper x ≤ p.F+2*p.w ∧ 4*p.energy < D.mean x
  | .inr y => D.ready o.1 (p.floor o.2.1) y

variable {D : Data X Y} {p : Parameters} {c : Cursor X}

theorem Inv.cap (H : Inv D p c) : (c.σ:ℝ) ≤ 4*p.F/p.v := by
  obtain ⟨hl,hu⟩ := D.ordered _ _ H.legal
  exact phase_sum_cap p.hv le_rfl (add_nonneg (hl.trans hu) hl) H.total

theorem Inv.limit (H : Inv D p c) : c.σ ≤ p.fuel := by
  exact_mod_cast H.cap.trans p.hfuel

theorem Inv.retain (H : Inv D p c) : (199/200)*p.energy ≤ p.floor c.σ := by
  have hq : (0:ℝ) < p.q := by linarith [p.hq]
  have hh := phase_retains_mean hq (H.cap.trans p.hcap)
  unfold Parameters.floor
  rw [mul_comm _ p.energy]
  exact mul_le_mul_of_nonneg_left hh (by linarith [p.hstart])

theorem Inv.floor_lb (H : Inv D p c) : 26/25 ≤ p.floor c.σ := by
  linarith only [H.retain,p.hstart]

/-- The proposed cost alone bounds s/q. No estimate on the output
of the second sift is invoked. -/
theorem Inv.pre_legal (H : Inv D p c) {s : ℕ} (hw : p.v*s ≤ D.upper c.x+p.w) :
    1 ≤ p.pre c.σ s := by
  have hq : (0:ℝ) < p.q := by linarith [p.hq]
  have hs : (s:ℝ) ≤ (p.q:ℝ)/1000 := by
    apply le_of_mul_le_mul_left _ p.hv
    linarith only [hw, H.high, p.hwide]
  have he : 999/1000 ≤ exp (-(s:ℝ)/p.q) := by
    have hr : -(1/1000:ℝ) ≤ -(s:ℝ)/p.q := by rw [le_div_iff₀ hq]; linarith
    linarith only [hr, add_one_le_exp (-(s:ℝ)/p.q)]
  have hη : 999/1000 ≤ 1 - 30/(p.q:ℝ) := by
    have hh : 30/(p.q:ℝ) ≤ 1/1000 := by rw [div_le_div_iff₀ hq (by norm_num)]; linarith [p.hq]
    linarith
  unfold Parameters.pre
  have hprod := mul_le_mul he hη (by norm_num) (exp_pos _).le
  have hnn := (show (0:ℝ) ≤ 999/1000 * (999/1000) by norm_num).trans hprod
  exact le_trans (by norm_num : (1:ℝ) ≤ 999/1000*(999/1000)*(26/25))
    (mul_le_mul hprod H.floor_lb (by norm_num) hnn)

theorem Inv.next (H : Inv D p c) {s : ℕ} {x : X} (h : Step D p c (.grow s x)) :
    Inv D p ⟨c.i+1,c.σ+s,x⟩ := by
  obtain ⟨hs, _, hw, hg⟩ := h
  obtain ⟨hx, hmean, a,b,ha,hb,hA,hB⟩ := hg (H.pre_legal hw)
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hcost := expansion_total_cost p.hv.le hs' p.hsmall ha hb
  have hv : 0 ≤ p.v*c.σ := mul_nonneg p.hv.le (Nat.cast_nonneg _)
  have hm := phase_max_invariant (D.ordered _ _ H.legal).2
    (show D.upper c.x + D.lower c.x ≤ 2*p.F by linarith [H.total]) H.high
    (show p.w ≤ p.v*s by nlinarith only [p.hsmall, p.hv, mul_le_mul_of_nonneg_left hs' p.hv.le]) ha hb
  refine ⟨hx,Nat.le.step H.before,?_,?_,?_,?_⟩
  · simpa only using (show c.i+1 ≤ p.first+(c.σ+s) by have := H.index; omega)
  · change D.upper x + D.lower x ≤ 2*p.F-p.v*((c.σ+s:ℕ):ℝ)/2
    rw [hA,hB,max_add_min,Nat.cast_add]
    linarith only [hcost,H.total]
  · exact hA.le.trans hm
  · change p.floor (c.σ+s) ≤ D.mean x
    have hh := one_expansion_mean (show (60:ℝ) ≤ p.q by linarith [p.hq]) hs'
    apply le_trans _ hmean
    have heq : p.floor (c.σ+s) = exp (-100*s/p.q) * p.floor c.σ := by
      unfold Parameters.floor
      rw [Nat.cast_add,mul_left_comm (exp _),← Real.exp_add]
      congr 2
      ring
    rw [heq, Parameters.pre]
    exact (mul_le_mul_of_nonneg_right hh (show 0 ≤ p.floor c.σ by linarith [H.floor_lb])).trans
      (le_of_eq (by ring))

theorem Inv.finish (H : Inv D p c) {y : Y} (h : Step D p c (.narrow y)) :
    Result D p (c.i,c.σ,.inr y) :=
  ⟨H.before, H.index, H.cap, H.cap.trans p.hcap, H.limit, H.retain, h⟩

theorem Inv.restart (H : Inv D p c) {x : X} (h : Step D p c (.restart x)) :
    Result D p (c.i,c.σ,.inl x) := by
  obtain ⟨hx,hcost,hm⟩ := h
  refine ⟨H.before, H.index, H.cap, H.cap.trans p.hcap, H.limit, H.retain, hx, ?_, ?_⟩
  · linarith only [hcost,H.high]
  · linarith only [H.retain,p.hstart,hm]

/-- A policy may require the buffer limit, cost cap, and lower bound
on the pre-sift energy; all three are proved at every call. -/
def Policy (D : Data X Y) (p : Parameters) (choose : Cursor X → Decision X Y) : Prop :=
  ∀ c : Cursor X, D.legal c.i c.x → p.first ≤ c.i → c.i ≤ p.first+p.fuel →
    D.upper c.x ≤ p.F+p.w → 26/25 ≤ p.floor c.σ → p.floor c.σ ≤ D.mean c.x →
    Step D p c (choose c)

theorem Policy.at_inv {choose : Cursor X → Decision X Y}
    (h : Policy D p choose) (H : Inv D p c) : Step D p c (choose c) :=
  h c H.legal H.before (H.index.trans (Nat.add_le_add_left H.limit _))
    H.high H.floor_lb H.mean

/-- Each expansion consumes one unit of fuel, while the accumulated
level sum grows by at least one. Even the final attempted growth cannot
overflow: it would contradict the cost invariant at the next state. -/
theorem run_aux {choose : Cursor X → Decision X Y} (h : Policy D p choose)
    (fuel : ℕ) (H : Inv D p c) (hleft : p.fuel ≤ c.σ + fuel) :
    ∃ o, run choose fuel c = some o ∧ Result D p o := by
  induction fuel generalizing c with
  | zero =>
    have hstep := h.at_inv H
    rw [run]
    cases he : choose c with
    | narrow y =>
      rw [he] at hstep
      exact ⟨_,rfl,H.finish hstep⟩
    | restart x =>
      rw [he] at hstep
      exact ⟨_,rfl,H.restart hstep⟩
    | grow s x =>
      rw [he] at hstep
      have hh : c.σ+s ≤ p.fuel := (H.next hstep).limit
      have hs : 1 ≤ s := hstep.1
      omega
  | succ k ih =>
    have hstep := h.at_inv H
    rw [run]
    cases he : choose c with
    | narrow y =>
      rw [he] at hstep
      exact ⟨_,rfl,H.finish hstep⟩
    | restart x =>
      rw [he] at hstep
      exact ⟨_,rfl,H.restart hstep⟩
    | grow s x =>
      rw [he] at hstep
      apply ih (H.next hstep)
      change p.fuel ≤ c.σ+s+k
      have hs : 1 ≤ s := hstep.1
      omega

/-- End-to-end phase control, with explicit entry conditions. -/
theorem run_phase {choose : Cursor X → Decision X Y} (h : Policy D p choose)
    {x : X} (hx : D.legal p.first x) (hcost : D.upper x ≤ p.F)
    (hmean : p.energy ≤ D.mean x) :
    ∃ o, run choose p.fuel ⟨p.first,0,x⟩ = some o ∧ Result D p o := by
  apply run_aux h
  · refine ⟨hx,le_rfl,le_rfl,?_,?_,?_⟩
    · change D.upper x + D.lower x ≤ 2*p.F-p.v*((0:ℕ):ℝ)/2
      rw [Nat.cast_zero]
      linarith only [hcost,(D.ordered _ _ hx).2]
    · exact hcost.trans (le_add_of_nonneg_right p.hw)
    · simpa [Parameters.floor] using hmean
  · simp

/-- Uniform per-phase contract. Buffer and cost increments are per phase
and do not have to be charged per individual expansion. -/
def One (D : Data X Y) (i : ℕ) (x : X) (fuel : ℕ) (w : ℝ) : Prop :=
  (∃ j b y, i ≤ j ∧ j ≤ i+fuel ∧ (199/200)*D.mean x ≤ b ∧ D.ready j b y) ∨
  (∃ j z, i ≤ j ∧ j ≤ i+fuel ∧ D.legal j z ∧
    D.upper z ≤ D.upper x+2*w ∧ 4*D.mean x < D.mean z)

/-- The only assumptions needed for One from the executable runner are a
choice of phase parameters, one-step policy, and their entry bounds. -/
theorem one_of_policy {choose : Cursor X → Decision X Y} {i fuel : ℕ} {w : ℝ}
    {x : X} (hx : D.legal i x) (hi : p.first = i) (hF : p.F = D.upper x)
    (hE : p.energy = D.mean x) (hf : p.fuel ≤ fuel) (hw : p.w ≤ w)
    (h : Policy D p choose) : One D i x fuel w := by
  subst i
  obtain ⟨⟨j,σ,o⟩,_,hr⟩ := run_phase h hx hF.ge hE.le
  obtain ⟨ha,hb,_,_,hl,hbnd,hr⟩ := hr
  change p.first ≤ j at ha
  change j ≤ p.first+σ at hb
  change σ ≤ p.fuel at hl
  have hj : j ≤ p.first+fuel := by omega
  cases o with
  | inl z =>
    change D.legal j z ∧ D.upper z ≤ p.F+2*p.w ∧ 4*p.energy < D.mean z at hr
    rw [hF,hE] at hr
    exact Or.inr ⟨j,z,ha,hj,hr.1,by linarith only [hw,hr.2.1],hr.2.2⟩
  | inr y =>
    rw [hE] at hbnd
    exact Or.inl ⟨j,p.floor σ,y,ha,hj,hbnd,hr⟩

/-- K completed calls can spend at most K times the per-call budget.
If the threshold is not reached earlier, exponential growth forces the
loop to exit by the K-th call. The same theorem handles the heavy case
with fuel = 0 and a threshold above the global energy ceiling. -/
theorem restart_loop (D : Data X Y) {start K fuel : ℕ} {w F e T : ℝ}
    (hw : 0 ≤ w) (he : 0 ≤ e) (hT : T ≤ (4:ℝ)^K * e)
    {x₀ : X} (hx : D.legal start x₀) (hF : D.upper x₀ ≤ F) (h0 : e ≤ D.mean x₀)
    (hstep : ∀ r : ℕ, r < K → ∀ i x, start ≤ i → i ≤ start+r*fuel →
      D.legal i x → D.upper x ≤ F+2*w*r → e ≤ D.mean x → D.mean x < T →
      One D i x fuel w) :
    (∃ j b y, start ≤ j ∧ j ≤ start+K*fuel ∧ (199/200)*e ≤ b ∧ D.ready j b y) ∨
    (∃ j z, start ≤ j ∧ j ≤ start+K*fuel ∧ D.legal j z ∧
      D.upper z ≤ F+2*w*K ∧ T ≤ D.mean z) := by
  by_contra hb
  push Not at hb
  have chain : ∀ r : ℕ, r ≤ K → ∃ i x, start ≤ i ∧ i ≤ start+r*fuel ∧ D.legal i x ∧
      D.upper x ≤ F+2*w*r ∧ (4:ℝ)^r*e ≤ D.mean x := by
    intro r hr
    induction r with
    | zero => exact ⟨start,x₀,le_rfl,by simp,hx,by simpa using hF,by simpa using h0⟩
    | succ r ih =>
      have hr' : r < K := hr
      obtain ⟨i,x,hi,hu,hx',hcost,hmean⟩ := ih hr'.le
      have hceiling : i ≤ start+K*fuel := hu.trans (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ hr'.le) _)
      have hbound : D.upper x ≤ F+2*w*K := by
        exact hcost.trans (add_le_add_right
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr'.le) (by positivity)) _)
      have hlt : D.mean x < T := hb.2 i x hi hceiling hx' hbound
      have hlo : e ≤ D.mean x :=
        (le_mul_of_one_le_left he (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4))).trans hmean
      rcases hstep r hr' i x hi hu hx' hcost hlo hlt with
       ⟨j,b,y,hij,hh,hb',hy⟩ | ⟨j,z,hij,hh,hz,hz',hg⟩
      · have hk : j ≤ start+K*fuel := by
          have hmul := Nat.mul_le_mul_right fuel hr
          rw [Nat.succ_mul] at hmul
          omega
        exact False.elim (hb.1 j b y (hi.trans hij) hk (by linarith only [hlo,hb']) hy)
      · refine ⟨j,z,hi.trans hij,?_,hz,?_,?_⟩
        · rw [Nat.succ_mul]; omega
        · rw [Nat.cast_succ]; linarith only [hcost,hz']
        · rw [pow_succ]; linarith only [hg,hmean]
  obtain ⟨i,x,hi,hu,hx',hc,hm⟩ := chain K le_rfl
  exact (hb.2 i x hi hu hx' hc).not_ge (hT.trans hm)

/-- Concrete non-heavy phase from the audit, with M = 10^9 and C₀ = 256.
The same numerical construction covers both choices of q. The integer q
itself is a safe fuel allocation even though the actual number of
expansions is bounded above by q/20000. -/
def calibrated (L : ℝ) (q i : ℕ) (F e : ℝ) (hL : 1 ≤ L)
    (hq : (30000:ℝ) ≤ q) (hs : (q:ℝ)^2 ≤ 4*L) (hF : F ≤ 512*L^2)
    (he : 21/20 ≤ e) : Parameters := by
  let v : ℝ := 10^9*L^2/q
  let w : ℝ := 10*L*q
  have hqp : (0:ℝ) < q := by linarith
  have hLp : 0 < L := by linarith
  have hv : 0 < v := by unfold v; positivity
  have hw : 0 ≤ w := by unfold w; positivity
  have hprod : v*q = 10^9*L^2 := by
    unfold v
    exact div_mul_cancel₀ _ hqp.ne'
  have hwprod : w*q ≤ 40*L^2 := by
    unfold w
    nlinarith only [mul_le_mul_of_nonneg_left hs hLp.le]
  have hsmall : w ≤ v/8 := by
    apply le_of_mul_le_mul_right _ hqp
    nlinarith only [hwprod,hprod,sq_nonneg L]
  have hw' : w ≤ 40*L^2 := (le_mul_of_one_le_right hw (by linarith : (1:ℝ) ≤ q)).trans hwprod
  have hcap : 4*F/v ≤ (q:ℝ)/20000 := by
    rw [div_le_iff₀ hv]
    nlinarith only [hprod,hF,sq_nonneg L]
  have hwide : F+2*w ≤ v*((q:ℝ)/1000) := by
    nlinarith only [hprod,hw',hF,sq_nonneg L]
  exact ⟨q,v,w,F,e,i,q,hq,hv,hw,hsmall,he,hcap,hwide,hcap.trans (by linarith)⟩

end
end Erdos160.Phase

#print axioms Erdos160.Phase.Inv.pre_legal
#print axioms Erdos160.Phase.run_phase
#print axioms Erdos160.Phase.one_of_policy
#print axioms Erdos160.Phase.restart_loop
#print axioms Erdos160.Phase.calibrated
