module

public import Erdos160.PhaseLoop
public import Erdos160.Sifting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The multilevel selection policy on actual subsets

Both sifts in a wide expansion act on the original autocorrelation.  The
second sift is needed only under the verified precondition supplied by
`Phase.Inv.pre_legal`. No existence hypothesis for narrow levels, a
retained rectangle, or termination is used.
-/

@[expose] public section

noncomputable section

namespace Erdos160.PhasePolicy

open Finset Real Sifting Phase

variable {G : Type*}

abbrev Pair (G : Type*) := Finset G × Finset G

def cost (D U : Finset G) : ℝ := log (2 * D.card) - log U.card

theorem real_card_pos {U : Finset G} (h : U.Nonempty) : (0:ℝ) < U.card :=
  Nat.cast_pos.mpr (card_pos.mpr h)

theorem cost_nonneg {D U : Finset G} (hU : U.Nonempty) (h : U ⊆ D) :
    0 ≤ cost D U := by
  apply sub_nonneg.mpr (log_le_log (real_card_pos hU) _)
  have hc : (U.card:ℝ) ≤ D.card := Nat.cast_le.mpr (card_le_card h)
  linarith only [hc, real_card_pos hU]

theorem cost_explicit {D U : Finset G} (hD : D.Nonempty) (hU : U.Nonempty) :
    cost D U = log (2 * (D.card:ℝ) / U.card) := by
  have := real_card_pos hD
  rw [cost, log_div (by positivity) (real_card_pos hU).ne']

theorem total_of_cost {D U H : Finset G} (hU : U.Nonempty) (hUD : U ⊆ D)
    (hH : H ⊆ D) {bound : ℝ} (hc : cost D U ≤ bound) :
    (H.card:ℝ) ≤ U.card * exp bound := by
  have pu := real_card_pos hU
  have pd := real_card_pos (hU.mono hUD)
  rw [cost_explicit (hU.mono hUD) hU, log_le_iff_le_exp (by positivity),
    div_le_iff₀ pu, mul_comm] at hc
  have hhd : (H.card:ℝ) ≤ D.card := Nat.cast_le.mpr (card_le_card hH)
  linarith only [hhd,hc,pd]

theorem cost_sift {D U W : Finset G} (hU : U.Nonempty) {a : ℝ} (ha : 0 < a)
    {q : ℕ} (h : a^q / 4 * U.card ≤ (W.card:ℝ)) :
    cost D W ≤ cost D U + (log 4 - q * log a) := by
  have pu := real_card_pos hU
  have ht := log_le_log (by positivity) h
  rw [log_mul (by positivity) pu.ne', log_div (by positivity) (by norm_num), log_pow] at ht
  unfold cost
  linarith only [ht]

theorem cost_wide {D U W : Finset G} (hU : U.Nonempty) {r : ℝ}
    (h : U.card * exp r < (W.card:ℝ)) :
    W.Nonempty ∧ cost D W ≤ cost D U - r := by
  have pu := real_card_pos hU
  have hp := mul_pos pu (exp_pos r)
  have ht := log_le_log hp h.le
  rw [log_mul pu.ne' (exp_pos r).ne', log_exp] at ht
  refine ⟨card_pos.mp (Nat.cast_pos.mp (hp.trans h)), ?_⟩
  unfold cost
  linarith only [ht]

theorem two_sifts_budget {L a : ℝ} {q : ℕ} (hL : 1 ≤ L) (ha : -log a ≤ 2*L)
    (hq : (1:ℝ) ≤ q) :
    2 * (log 4 - q * log a) ≤ 10*L*q := by
  have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  have hn := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg q)
  have hm := mul_le_mul hL hq (by norm_num) (by linarith)
  linarith only [hl,hn,hm]

theorem small_bad_ratio {q : ℕ} (hq : (30000:ℝ) ≤ q) :
    4 * (1 - 30/(q:ℝ))^q ≤ 1 / 10^8 := by
  have hp : (0:ℝ) < q := by linarith
  have ht : 30/(q:ℝ) ≤ 1 := by rw [div_le_one hp]; linarith
  have he : 1 - 30/(q:ℝ) ≤ exp (-(30/(q:ℝ))) := by linarith [add_one_le_exp (-(30/(q:ℝ)))]
  have he' : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have hpow : (2:ℝ)^(30:ℕ) ≤ exp 30 := by
    simpa using (pow_le_pow_left₀ (by norm_num) he' 30).trans_eq (exp_nat_mul 1 30).symm
  have hbound := pow_le_pow_left₀ (sub_nonneg.mpr ht) he q
  rw [← exp_nat_mul, show (q:ℝ) * -(30/(q:ℝ)) = -30 by field_simp, exp_neg] at hbound
  have hp' := one_div_le_one_div_of_le (by norm_num) hpow
  rw [one_div (exp _)] at hp'
  linarith only [hp',hbound]

def legal (D : Finset G) (H : ℕ → Finset G) (i : ℕ) (x : Pair G) : Prop :=
  H i ⊆ D ∧ x.1.Nonempty ∧ x.2.Nonempty ∧ x.1 ⊆ H i ∧ x.2 ⊆ H i ∧
  cost D x.2 ≤ cost D x.1

variable [AddCommGroup G] [DecidableEq G]

def mean (A : Finset G) (a : ℝ) (U V : Finset G) : ℝ :=
  (∑ x ∈ U, ∑ y ∈ V, phi A a x y) / ((U.card : ℝ) * V.card)

theorem mean_symm (A : Finset G) (a : ℝ) (U V : Finset G) :
    mean A a U V = mean A a V U := by
  unfold mean
  rw [sum_comm,mul_comm (U.card:ℝ)]
  congr 1
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => phi_symm A a x y

theorem mean_upper {A U V : Finset G} (hA : A.Nonempty) (hU : U.Nonempty)
    (hV : V.Nonempty) {a : ℝ} (ha : 0 < a) :
    mean A a U V ≤ 1/a := by
  rw [mean, div_le_iff₀ (mul_pos (real_card_pos hU) (real_card_pos hV))]
  calc
    _ ≤ ∑ _x ∈ U, ∑ _y ∈ V, 1/a :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => phi_upper hA ha x y
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring

/-- Order a pair by decreasing cost without changing the mean. -/
theorem order_pair (A : Finset G) (a : ℝ) {D U V : Finset G} {H : ℕ → Finset G} {i : ℕ}
    (hH : H i ⊆ D) (hU : U.Nonempty) (hV : V.Nonempty) (hu : U ⊆ H i) (hv : V ⊆ H i) :
    ∃ z : Pair G, legal D H i z ∧ mean A a z.1 z.2 = mean A a U V ∧
      cost D z.1 = max (cost D U) (cost D V) ∧ cost D z.2 = min (cost D U) (cost D V) := by
  rcases le_total (cost D V) (cost D U) with h | h
  · exact ⟨(U,V),⟨hH,hU,hV,hu,hv,h⟩,rfl,(max_eq_left h).symm,(min_eq_right h).symm⟩
  · exact ⟨(V,U),⟨hH,hV,hU,hv,hu,h⟩,mean_symm ..,(max_eq_right h).symm,(min_eq_left h).symm⟩

def level (A : Finset G) (a : ℝ) (H W₂ : Finset G) (θ : ℝ) (s : ℕ) : Finset G :=
  H.filter fun x => exp (-(s:ℝ)) * W₂.card ≤ ((W₂.filter fun y => θ ≤ phi A a x y).card : ℝ)

/-- The input for stratified smoothing; in the terminal regime take q = 1. -/
structure Ready (A D : Finset G) (H : ℕ → Finset G) (a : ℝ) (q : ℕ)
    (v budget η : ℝ) (i : ℕ) (b : ℝ) (W : Pair G) : Prop where
  hW₁ : W.1.Nonempty
  hW₂ : W.2.Nonempty
  hsub₁ : W.1 ⊆ H i
  hsub₂ : W.2 ⊆ H i
  hcost₁ : cost D W.1 ≤ budget
  hcost₂ : cost D W.2 ≤ budget
  hself₁ : mean A a W.1 W.1 ≤ 8*b
  hself₂ : mean A a W.2 W.2 ≤ 8*b
  hη : η ≤ 1/1000
  hbad : (((W.1 ×ˢ W.2).filter fun z => phi A a z.1 z.2 < (1-η)*b).card : ℝ) ≤
    1/10^8 * ((W.1.card:ℝ) * W.2.card)
  hwidth : ∀ s : ℕ, 1 ≤ s → s ≤ q →
    ((level A a (H (i+1)) W.2 ((1-η)*b) s).card : ℝ) ≤ W.1.card * exp (v*s)
  htotal : ((H (i+1)).card:ℝ) ≤ W.1.card * exp (v*q)

def model (A D : Finset G) (H : ℕ → Finset G) (a : ℝ) (q : ℕ)
    (v budget η : ℝ) : Phase.Data (Pair G) (Pair G) where
  legal := legal D H
  upper := fun x => cost D x.1
  lower := fun x => cost D x.2
  mean := fun x => mean A a x.1 x.2
  ordered := by
    rintro i x ⟨hH,_,hV,_,hv,h⟩
    exact ⟨cost_nonneg hV (hv.trans hH),h⟩
  ready := Ready A D H a q v budget η

theorem ordered_initial {A D U V : Finset G} {a L : ℝ} {H : ℕ → Finset G}
    (hH : H 0 ⊆ D) (hU : U.Nonempty) (hV : V.Nonempty) (hu : U ⊆ H 0) (hv : V ⊆ H 0)
    (hcu : cost D U ≤ 256*L^2) (hcv : cost D V ≤ 256*L^2)
    (he : 21/20 ≤ mean A a U V) :
    ∃ z, legal D H 0 z ∧ cost D z.1 ≤ 256*L^2 ∧ 21/20 ≤ mean A a z.1 z.2 := by
  obtain ⟨z,hz,hm,hc,_⟩ := order_pair A a hH hU hV hu hv
  exact ⟨z,hz,hc.le.trans (max_le hcu hcv),he.trans hm.ge⟩

theorem eta_bound {q : ℕ} (hq : (30000:ℝ) ≤ q) :
    0 < 30/(q:ℝ) ∧ 30/(q:ℝ) ≤ 1/1000 := by
  have hp : (0:ℝ) < q := by linarith
  exact ⟨by positivity,by rw [div_le_div_iff₀ hp (by norm_num)]; linarith⟩

variable [Fintype G] {A D : Finset G} {H : ℕ → Finset G} {a b : ℝ}

/-- The first sift, with the same error bound for all three regimes. -/
theorem first_sift {U V : Finset G} (hA : A.Nonempty) (ha : 0 < a) (hU : U.Nonempty)
    (hV : V.Nonempty) {q : ℕ} (hq : (30000:ℝ) ≤ q) (hb : 1 ≤ b) (hm : b ≤ mean A a U V) :
    ∃ W₁ W₂, LargePair a q U V W₁ W₂ ∧
      (((W₁ ×ˢ W₂).filter fun z => phi A a z.1 z.2 < (1-30/(q:ℝ))*b).card : ℝ) ≤
        1/10^8 * ((W₁.card:ℝ)*W₂.card) := by
  have hmean := (le_div_iff₀ (mul_pos (real_card_pos hU) (real_card_pos hV))).mp hm
  rw [mul_comm] at hmean
  have hmoment := moment_of_mean ha hb hmean q
  obtain ⟨hη,hη'⟩ := eta_bound hq
  obtain ⟨W₁,W₂,hpair,hbad⟩ := sift_bad hA hU hV ha hb hη (by linarith) hmoment
  exact ⟨W₁,W₂,hpair,hbad.trans (mul_le_mul_of_nonneg_right (small_bad_ratio hq)
    (by positivity))⟩

/-- A wide level yields a potential expansion. Its level budget follows
from the size of P alone. The conditional part, including the second
sift and reordering, has no further quantitative prerequisites. -/
theorem grow_step (hA : A.Nonempty) (ha : 0 < a) (p : Parameters)
    (budget : ℝ) (c : Cursor (Pair G)) {W₁ W₂ : Finset G} {s : ℕ}
    (hs : 1 ≤ s) (hs' : s ≤ p.q) (hnext : H (c.i+1) ⊆ D)
    (hW₁ : W₁.Nonempty) (hW₂ : W₂.Nonempty) (hsub : W₂ ⊆ H (c.i+1))
    (h1 : cost D W₁ ≤ cost D c.x.1 + (log 4 - p.q * log a))
    (h2 : cost D W₂ ≤ cost D c.x.2 + (log 4 - p.q * log a))
    (hw : 2 * (log 4 - p.q * log a) ≤ p.w)
    (hb : 26/25 ≤ p.floor c.σ)
    (hwide : W₁.card * exp (p.v*s) <
      ((level A a (H (c.i+1)) W₂ ((1-30/(p.q:ℝ))*p.floor c.σ) s).card : ℝ)) :
    ∃ d, Step (model A D H a p.q p.v budget (30/p.q)) p c d := by
  let θ := (1-30/(p.q:ℝ))*p.floor c.σ
  let P := level A a (H (c.i+1)) W₂ θ s
  obtain ⟨hP,hcost⟩ : P.Nonempty ∧ cost D P ≤ cost D W₁ - p.v*s :=
    cost_wide hW₁ hwide
  have hPH : P ⊆ H (c.i+1) := filter_subset ..
  have hvs : p.v*s ≤ cost D c.x.1+p.w := by
    linarith only [cost_nonneg hP (hPH.trans hnext), hcost,h1,hw,p.hw]
  by_cases hpre : 1 ≤ p.pre c.σ s
  · have hq : (0:ℝ) < p.q := by linarith [p.hq]
    have hqn : 0 < p.q := Nat.cast_pos.mp hq
    let ρ := exp (-(s:ℝ)/p.q)
    have hρ : ρ^p.q = exp (-(s:ℝ)) := by
      unfold ρ
      rw [← exp_nat_mul, mul_div_cancel₀ _ hq.ne']
    have hθ : 0 ≤ θ := mul_nonneg (by linarith [(eta_bound p.hq).2]) (by linarith)
    have hρθ : ρ * θ = p.pre c.σ s := (mul_assoc ..).symm
    have hLevel : ∀ x ∈ P, ρ^p.q * W₂.card ≤
        ((W₂.filter fun y => θ ≤ phi A a x y).card : ℝ) := by
      rw [hρ]
      exact fun _ hx => (mem_filter.mp hx).2
    obtain ⟨U,V,⟨hu,hv,hU,hV,hcu,hcv⟩,hm⟩ :=
      sift_level hA hP hW₂ ha hθ (hpre.trans hρθ.ge) hqn hLevel
    obtain ⟨z,hz,hmean,hmax,hmin⟩ :=
      order_pair A a hnext hU hV (hu.trans hPH) (hv.trans hsub)
    refine ⟨.grow s z,hs,hs',hvs,fun _ => ⟨hz,?_,cost D U,cost D V,?_,?_,hmax,hmin⟩⟩
    · change _ ≤ mean A a z.1 z.2
      rw [hmean,← hρθ,mean,le_div_iff₀ (mul_pos (real_card_pos hU) (real_card_pos hV))]
      exact hm
    · change cost D U ≤ cost D c.x.1 - p.v*s + p.w
      linarith only [cost_sift (D:=D) hP ha hcu,hcost,h1,hw]
    · change cost D V ≤ cost D c.x.2 + p.w
      linarith only [cost_sift (D:=D) hW₂ ha hcv,h2,hw]
  · exact ⟨.grow s c.x,hs,hs',hvs,fun h => False.elim (hpre h)⟩

/-- The actual local trichotomy. The width test ranges over *all*
levels 1 through q of the next buffer. -/
theorem phase_step (hA : A.Nonempty) (ha : 0 < a) (p : Parameters)
    {budget : ℝ} (hbudget : p.F+2*p.w ≤ budget) (hvq : budget ≤ p.v*p.q)
    (hw : 2 * (log 4 - p.q * log a) ≤ p.w)
    (c : Cursor (Pair G)) (hlegal : legal D H c.i c.x)
    (hmon : H c.i ⊆ H (c.i+1)) (hnext : H (c.i+1) ⊆ D)
    (hhigh : cost D c.x.1 ≤ p.F+p.w) (hb : 26/25 ≤ p.floor c.σ)
    (hme : p.floor c.σ ≤ mean A a c.x.1 c.x.2) :
    ∃ d, Step (model A D H a p.q p.v budget (30/p.q)) p c d := by
  obtain ⟨hH,hU,hV,hu,hv,hord⟩ := hlegal
  obtain ⟨W₁,W₂,⟨hpu,hpv,hW₁,hW₂,hcu,hcv⟩,hbad⟩ :=
    first_sift hA ha hU hV p.hq (by linarith) hme
  have hW₁H := hpu.trans hu
  have hW₂H := hpv.trans hv
  have h1 := cost_sift (D:=D) hU ha hcu
  have h2 := cost_sift (D:=D) hV ha hcv
  have h1' : cost D W₁ ≤ cost D c.x.1 + p.w := by linarith only [h1,hw,p.hw]
  have h2' : cost D W₂ ≤ cost D c.x.1 + p.w := by linarith only [h2,hord,hw,p.hw]
  by_cases hself₁ : mean A a W₁ W₁ ≤ 8*p.floor c.σ
  · by_cases hself₂ : mean A a W₂ W₂ ≤ 8*p.floor c.σ
    · by_cases widths : ∀ s : ℕ, 1 ≤ s → s ≤ p.q →
        ((level A a (H (c.i+1)) W₂ ((1-30/(p.q:ℝ))*p.floor c.σ) s).card : ℝ) ≤
          W₁.card * exp (p.v*s)
      · have hb1 : cost D W₁ ≤ budget := by linarith only [h1',hhigh,hbudget]
        have hb2 : cost D W₂ ≤ budget := by linarith only [h2',hhigh,hbudget]
        exact ⟨.narrow (W₁,W₂), (show Ready A D H a p.q p.v budget (30/p.q) c.i
          (p.floor c.σ) (W₁,W₂) from ⟨hW₁,hW₂,hW₁H,hW₂H,hb1,hb2,hself₁,hself₂,
          (eta_bound p.hq).2,hbad,widths,total_of_cost hW₁ (hW₁H.trans hH) hnext (hb1.trans hvq)⟩)⟩
      · push Not at widths
        obtain ⟨s,hs,hs',hwid⟩ := widths
        exact grow_step hA ha p budget c hs hs' hnext hW₁ hW₂ (hW₂H.trans hmon)
          h1 h2 hw hb hwid
    · exact ⟨.restart (W₂,W₂),⟨hH,hW₂,hW₂,hW₂H,hW₂H,le_rfl⟩,h2',lt_of_not_ge hself₂⟩
  · exact ⟨.restart (W₁,W₁),⟨hH,hW₁,hW₁,hW₁H,hW₁H,le_rfl⟩,h1',lt_of_not_ge hself₁⟩

/-- The noncomputable choice here is only over admissible finite sift
decisions. Even on impossible inputs the runner is total. -/
theorem policy_exists (hA : A.Nonempty) (ha : 0 < a) (p : Parameters)
    {budget : ℝ} (hbudget : p.F+2*p.w ≤ budget) (hvq : budget ≤ p.v*p.q)
    (hw : 2 * (log 4 - p.q * log a) ≤ p.w)
    (hbuf : ∀ i, p.first ≤ i → i ≤ p.first+p.fuel → H i ⊆ H (i+1) ∧ H (i+1) ⊆ D) :
    ∃ choose, Policy (model A D H a p.q p.v budget (30/p.q)) p choose := by
  let M := model A D H a p.q p.v budget (30/p.q)
  have pick : ∀ c : Cursor (Pair G), ∃ d : Decision (Pair G) (Pair G),
      (∃ d', Step M p c d') → Step M p c d := by
    intro c
    by_cases h : ∃ d', Step M p c d'
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨.restart c.x,fun hx => False.elim (h hx)⟩
  refine ⟨fun c => (pick c).choose,?_⟩
  intro c hc h0 hi hhigh hb hm
  obtain ⟨hmono,hsub⟩ := hbuf _ h0 hi
  exact (pick c).choose_spec
    (phase_step hA ha p hbudget hvq hw c hc hmono hsub hhigh hb hm)

/-- One calibrated phase: every sift and every wide expansion is
implemented using `Sifting`, including the first moment estimate. -/
theorem one_nonheavy (hA : A.Nonempty) (ha : 0 < a) {L : ℝ} (hL : 1 ≤ L)
    (hlog : -log a ≤ 2*L) {q i : ℕ} (hq : (30000:ℝ) ≤ q) (hs : (q:ℝ)^2 ≤ 4*L)
    (hbuf : ∀ j, i ≤ j → j ≤ i+q → H j ⊆ H (j+1) ∧ H (j+1) ⊆ D)
    {x : Pair G} (hx : legal D H i x)
    (hc : cost D x.1 ≤ 512*L^2) (he : 21/20 ≤ mean A a x.1 x.2) :
    One (model A D H a q (10^9*L^2/q) (768*L^2) (30/q)) i x q (10*L*q) := by
  let p := calibrated L q i (cost D x.1) (mean A a x.1 x.2) hL hq hs hc he
  have hp : (0:ℝ) < q := by linarith
  have hL' : 0 < L := by linarith
  have hw : 10*L*q ≤ 40*L^2 := by
    have hh := le_mul_of_one_le_right (show 0 ≤ 10*L*q by positivity)
      (show (1:ℝ) ≤ q by linarith)
    linarith only [hh,mul_le_mul_of_nonneg_left hs hL'.le]
  have hbudget : p.F + 2*p.w ≤ 768*L^2 := by
    change cost D x.1 + 2*(10*L*q) ≤ _
    linarith only [hc,hw,sq_nonneg L]
  have hvq : 768*L^2 ≤ p.v*p.q := by
    change _ ≤ 10^9*L^2/q*q
    rw [div_mul_cancel₀ _ hp.ne']
    linarith only [sq_nonneg L]
  obtain ⟨_,hpolicy⟩ := policy_exists hA ha p hbudget hvq
    (two_sifts_budget hL hlog (show (1:ℝ) ≤ q by linarith)) hbuf
  exact one_of_policy (p:=p) hx rfl rfl rfl le_rfl le_rfl hpolicy

/-- K successive calls in either nonheavy regime. Buffer indices and
costs are accounted for cumulatively; K is not the number of expansions. -/
theorem nonheavy_loop (hA : A.Nonempty) (ha : 0 < a) {L : ℝ} (hL : 1 ≤ L)
    (hlog : -log a ≤ 2*L) {q start K : ℕ} (hq : (30000:ℝ) ≤ q) (hs : (q:ℝ)^2 ≤ 4*L)
    (hbuf : ∀ j, start ≤ j → j ≤ start+K*q → H j ⊆ H (j+1) ∧ H (j+1) ⊆ D)
    {x : Pair G} (hx : legal D H start x)
    {F e T : ℝ} (hc : cost D x.1 ≤ F) (he : 21/20 ≤ e) (hm : e ≤ mean A a x.1 x.2)
    (hK : T ≤ (4:ℝ)^K * e) (hcap : F + 2*(10*L*q)*K ≤ 512*L^2) :
    (∃ j b W, start ≤ j ∧ j ≤ start+K*q ∧ (199/200)*e ≤ b ∧
      Ready A D H a q (10^9*L^2/q) (768*L^2) (30/q) j b W) ∨
    (∃ j z, start ≤ j ∧ j ≤ start+K*q ∧ legal D H j z ∧
      cost D z.1 ≤ F+2*(10*L*q)*K ∧ T ≤ mean A a z.1 z.2) := by
  let M := model A D H a q (10^9*L^2/q) (768*L^2) (30/q)
  have hLp : 0 < L := by linarith
  apply restart_loop M (start:=start) (fuel:=q) (w:=10*L*q) (x₀:=x) (by positivity)
    (by linarith) hK hx hc hm
  intro r hr i z hi hi' hzi hcost hmean _
  have hidx : i+q ≤ start+K*q := by
    have hrq := Nat.mul_le_mul_right q hr
    rw [Nat.succ_mul] at hrq
    omega
  have hz : cost D z.1 ≤ 512*L^2 := by
    refine le_trans hcost (le_trans ?_ hcap)
    exact add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr.le)
      (by positivity)) _
  exact one_nonheavy hA ha hL hlog hq hs
    (fun j hj hj' => hbuf j (hi.trans hj) (hj'.trans hidx)) hzi hz (he.trans hmean)

/-- No expansion is attempted in the terminal regime. The first
sift only is used, with degree 30000 and loss 1/1000. A single
smoothing layer suffices; its width follows from the cost cap. -/
theorem one_heavy (hA : A.Nonempty) (ha : 0 < a) {L : ℝ} (hL : 1 ≤ L)
    (hlog : -log a ≤ 2*L) {i : ℕ} (hnext : H (i+1) ⊆ D)
    {x : Pair G} (hx : legal D H i x)
    (hc : cost D x.1 + 100000*L ≤ 10^6*L^2) (he : 1 ≤ mean A a x.1 x.2) :
    One (model A D H a 1 (10^6*L^2) (10^6*L^2) (1/1000)) i x 0 (100000*L) := by
  let b := mean A a x.1 x.2
  obtain ⟨hH,hU,hV,hu,hv,hord⟩ := hx
  obtain ⟨W₁,W₂,⟨hpu,hpv,hW₁,hW₂,hcu,hcv⟩,hbad⟩ :=
    first_sift hA ha hU hV (q:=30000) (by norm_num) he (le_refl b)
  have hW₁H := hpu.trans hu
  have hW₂H := hpv.trans hv
  have hw : log 4 - ((30000:ℕ):ℝ)*log a ≤ 100000*L := by
    norm_num
    linarith only [hL,hlog,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have h1 : cost D W₁ ≤ cost D x.1 + 100000*L := by
    linarith only [cost_sift (D:=D) hU ha hcu,hw]
  have h2 : cost D W₂ ≤ cost D x.1 + 100000*L := by
    linarith only [cost_sift (D:=D) hV ha hcv,hord,hw]
  have hb : 1 ≤ b := he
  by_cases hself₁ : mean A a W₁ W₁ ≤ 8*b
  · by_cases hself₂ : mean A a W₂ W₂ ≤ 8*b
    · have htotal := total_of_cost hW₁ (hW₁H.trans hH) hnext (h1.trans hc)
      have hbad' : (((W₁ ×ˢ W₂).filter fun z => phi A a z.1 z.2 < (1-1/1000)*b).card : ℝ) ≤
          1/10^8 * ((W₁.card:ℝ)*W₂.card) := by
        norm_num at hbad ⊢
        exact hbad
      have hready : Ready A D H a 1 (10^6*L^2) (10^6*L^2) (1/1000) i b (W₁,W₂) := by
        refine ⟨hW₁,hW₂,hW₁H,hW₂H,h1.trans hc,h2.trans hc,hself₁,hself₂,le_rfl,hbad',?_,?_⟩
        · intro s hs hs'
          have heq : s = 1 := by omega
          subst s
          rw [Nat.cast_one,mul_one]
          exact (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans htotal
        · simpa only [Nat.cast_one,mul_one] using htotal
      exact Or.inl ⟨i,b,(W₁,W₂),le_rfl,le_rfl,
        show 199/200*b ≤ b by linarith,hready⟩
    · exact Or.inr ⟨i,(W₂,W₂),le_rfl,le_rfl,⟨hH,hW₂,hW₂,hW₂H,hW₂H,le_rfl⟩,
        show cost D W₂ ≤ cost D x.1 + 2*(100000*L) by linarith,
        show 4*b < mean A a W₂ W₂ by linarith⟩
  · exact Or.inr ⟨i,(W₁,W₁),le_rfl,le_rfl,⟨hH,hW₁,hW₁,hW₁H,hW₁H,le_rfl⟩,
      show cost D W₁ ≤ cost D x.1 + 2*(100000*L) by linarith,
      show 4*b < mean A a W₁ W₁ by linarith⟩

theorem heavy_loop (hA : A.Nonempty) (ha : 0 < a) {L : ℝ} (hL : 1 ≤ L)
    (hlog : -log a ≤ 2*L) {i K : ℕ} (hnext : H (i+1) ⊆ D)
    {x : Pair G} (hx : legal D H i x) {F e : ℝ}
    (hc : cost D x.1 ≤ F) (he : 1 ≤ e) (hm : e ≤ mean A a x.1 x.2)
    (hK : 1/a < (4:ℝ)^K * e) (hcap : F + 2*(100000*L)*K ≤ 10^6*L^2) :
    ∃ b W, (199/200)*e ≤ b ∧
      Ready A D H a 1 (10^6*L^2) (10^6*L^2) (1/1000) i b W := by
  let M := model A D H a 1 (10^6*L^2) (10^6*L^2) (1/1000)
  have hw : 0 ≤ 100000*L := by linarith
  have h := restart_loop M (start:=i) (K:=K) (fuel:=0) (x₀:=x)
    hw (by linarith : 0 ≤ e) le_rfl hx hc hm
  have hstep : ∀ r : ℕ, r < K → ∀ j z, i ≤ j → j ≤ i+r*0 →
      M.legal j z → M.upper z ≤ F+2*(100000*L)*r → e ≤ M.mean z →
      M.mean z < (4:ℝ)^K*e → One M j z 0 (100000*L) := by
    intro r hr j z hij hji hz hcost hmean _
    have hj : j = i := by omega
    subst j
    apply one_heavy hA ha hL hlog hnext hz _ (he.trans hmean)
    have hlt : (r:ℝ)+1 ≤ K := by exact_mod_cast hr
    change cost D z.1 ≤ F+2*(100000*L)*r at hcost
    linarith only [hcap,hcost,hw,mul_le_mul_of_nonneg_left hlt hw]
  rcases h hstep with ⟨j,b,W,hij,hji,hb,hW⟩ | ⟨j,z,_,_,hz,_,hhigh⟩
  · have hj : j = i := by omega
    subst j
    exact ⟨b,W,hb,hW⟩
  · exact False.elim (hK.not_ge (hhigh.trans (mean_upper hA hz.2.1 hz.2.2.1 ha)))

end Erdos160.PhasePolicy

#print axioms Erdos160.PhasePolicy.policy_exists
#print axioms Erdos160.PhasePolicy.nonheavy_loop
#print axioms Erdos160.PhasePolicy.heavy_loop
