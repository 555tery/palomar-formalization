module

public import Erdos160.OutcomeBridge
public import Erdos160.CyclicChang
public import Erdos160.PhaseScales
public import Erdos160.LocalBudgets
public import Erdos160.FourierBands

/-!
# Four exits from multilevel smoothing, with explicit radius and rank

The sparse branch applies Chang to W₁ in D; the remaining branches
apply it to X in D₀. In each case the peak is transferred to a translate
of the original set, with the loss from choosing the first centre.
-/

@[expose] public section

noncomputable section

namespace E160.Audit

open Finset Real Erdos160 Erdos160.Bands

variable {n : ℕ} [NeZero n] {x : Region n} {Λ : Finset (Freq n)}
    {A P B U V X : Finset (ZMod n)} {u z L b : ℝ} {m : ℕ}


structure RegimeInput (x : Region n) (A P B U V X : Finset (ZMod n))
    (Λ : Finset (Freq n)) (u z L b : ℝ) (m : ℕ) : Prop where
  hL : (10:ℝ)^16 ≤ L
  ha : A.Nonempty
  ht : ∃ t, ∀ w ∈ P, w + t ∈ A
  hden : 9999/10000*density A x.B ≤ density P B
  hrank : bohrRank Λ = x.d
  hreg : BohrRegular Λ u
  hreg₀ : BohrRegular Λ z
  hu : u ≤ 1
  hz : z ≤ 1
  hloss : x.ρ ≤ u * (10^54*x.d^4*L^2)
  hloss₀ : x.ρ ≤ z * (10^54*x.d^4*L^2)
  hX : X ⊆ cyclicBohr Λ z
  hw : Witness P B U V X b
  hxc : log (4 / ((X.card:ℝ) / (cyclicBohr Λ z).card)) ≤ 3 + (m:ℝ)*(10^6 * L^2)
  hU : U ⊆ cyclicBohr Λ u
  huc : log (4 / ((U.card:ℝ) / (cyclicBohr Λ u).card)) ≤ 2 + 10^6*L^2


/-- Round up the spectral bound exactly once and absorb the ceiling in the rank. -/
private theorem controlled {r θ R : ℝ} {Y : Finset (ZMod n)} (hL : 1 ≤ L)
    (hrank : bohrRank Λ = x.d) (hreg : BohrRegular Λ r) (hr : r ≤ 1)
    (hloss : x.ρ ≤ r * (10^54*x.d^4*L^2)) (hY : Y.Nonempty)
    (hYB : Y ⊆ cyclicBohr Λ r) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hR : 8/θ^2 * log (4 / ((Y.card:ℝ) / (cyclicBohr Λ r).card)) + 1 ≤ R)
    (hcap : R ≤ 10^40*L^4) :
    ∃ y : Region n, x.ρ ≤ y.ρ * shrink x.d L ∧ y.d - x.d ≤ R ∧ Controls y.B Y θ := by
  let ξ := (Y.card:ℝ) / (cyclicBohr Λ r).card
  let a := 8/θ^2 * log (4/ξ)
  let t := ⌈a⌉₊
  have pB : (0:ℝ) < (cyclicBohr Λ r).card := by
    exact_mod_cast card_pos.mpr (cyclicBohr_nonempty Λ hreg.1.le)
  have pY : (0:ℝ) < Y.card := by exact_mod_cast card_pos.mpr hY
  have hξ : 0 < ξ := div_pos pY pB
  have hξ' : ξ ≤ 1 := (div_le_one pB).mpr (by exact_mod_cast card_le_card hYB)
  have ha : 0 < a := mul_pos (by positivity) (log_pos ((one_lt_div hξ).mpr (by linarith)))
  have ht : a ≤ (t:ℝ) := Nat.le_ceil a
  have htpos := ha.trans_le ht
  have htR : (t:ℝ) ≤ R := (Nat.ceil_lt_add_one ha.le).le.trans hR
  obtain ⟨Λ',r',_,hc,hreg',hle,hlo,_,hcontrol⟩ :=
    cyclic_local_chang hreg hr hYB hξ (div_mul_cancel₀ _ pB.ne').le
      hθ hθ' (τ := 1/10000) (by norm_num) (by norm_num) ht
  let y : Region n := ⟨Λ',r',hreg',hle.trans hr⟩
  have hd : 1 ≤ x.d := one_le_bohrRank _
  have pd : 0 < x.d := zero_lt_one.trans_le hd
  rw [hrank, div_le_iff₀ (by positivity)] at hlo
  have h2 : r ≤ r' * (10^13 * x.d^2 * (t:ℝ)) := by
    have hu : 0 ≤ r' * x.d^2 * (t:ℝ) := by have := hreg'.1; positivity
    linarith only [hlo,hu]
  have hrk := bohr_rank_cost hc
  rw [hrank] at hrk
  exact ⟨y,compose_radius_budget x.regular.1.le hd hL htpos (htR.trans hcap) hloss h2,
    hrk.trans htR,fun k hk => (hcontrol k hk).2⟩

namespace RegimeInput

variable (h : RegimeInput x A P B U V X Λ u z L b m)

include h

private theorem scale : 1 ≤ L := by linarith only [h.hL]

private theorem finish {y : Region n} {M D : ℝ}
    (hρ : x.ρ ≤ y.ρ * shrink x.d L) (hr : y.d - x.d ≤ D)
    (hgain : Gain L 1 (M*(9999/10000)) D) (hp : Peak P B y.B M) :
    Outcome L x A := by
  obtain ⟨t,ht⟩ := h.ht
  obtain ⟨w,hw⟩ := hp
  exact outcome_of_peak h.ha (zero_lt_one.trans_le h.scale) ht h.hw.hnB h.hden hρ hr hgain hw

private theorem direct {R : ℝ} (hR : 32 * (3+10^6 * (m:ℝ) * L^2) + 1 ≤ R)
    (hcap : R ≤ 10^40 * L^4) :
    ∃ y : Region n, x.ρ ≤ y.ρ * shrink x.d L ∧ y.d - x.d ≤ R ∧ Controls y.B X (1/2) := by
  refine controlled h.scale h.hrank h.hreg₀ h.hz h.hloss₀ h.hw.hnX h.hX (by norm_num)
    (by norm_num) ?_ hcap
  norm_num
  linarith only [h.hxc,hR]


private theorem sparse (hb : 199/200 * (21/20) ≤ b) (hE : mass P B X ≤ √L) :
    Outcome L x A := by
  have hL := h.scale
  have hs : 1 ≤ √L := one_le_sqrt.mpr hL
  have hp := zero_lt_one.trans_le hs
  have hθ : 0 < (1/10000) / √L := by positivity
  have hθ' : (1/10000) / √L ≤ 1 := (div_le_one hp).mpr (by linarith)
  have hc : 8 / ((1/10000) / √L)^2 * log (4 / ((U.card:ℝ) / (cyclicBohr Λ u).card))
      + 1 ≤ 10^40*L^3 := by
    refine cheap_rank_budget hL ?_
    have heq : 8 / ((1/10000) / √L)^2 = 8 * (10000 * √L)^2 := by field_simp
    rw [heq]
    exact add_le_add_left (mul_le_mul_of_nonneg_left h.huc (by positivity)) _
  have hcap : 10^40*L^3 ≤ 10^40*L^4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide : 3 ≤ 4)) (by norm_num)
  obtain ⟨y,hρ,hr,hctl⟩ :=
    controlled hL h.hrank h.hreg h.hu h.hloss h.hw.hnU h.hU hθ hθ' hc hcap
  have hpeak := h.hw.sparse y.nonempty hp hE hctl
  exact h.finish hρ hr (gain_cheap (by linarith only [hb] : 995/1000 * (21/20) ≤ b)
    le_rfl le_rfl) hpeak

private theorem cap :
    10^40*(√L)^7 * log L ≤ 10^40*L^4 := by
  obtain ⟨hlog,hc,_⟩ := large_log_scales h.hL
  have hL₀ := zero_lt_one.trans_le h.scale
  calc
    _ ≤ 10^40*(√L)^7 * √L :=
      mul_le_mul_of_nonneg_left (by linarith only [hlog,hc]) (by positivity)
    _ = _ := by
      rw [mul_assoc, ← pow_succ, show 7+1=2*4 by decide, pow_mul, sq_sqrt hL₀.le]

/-- First phase: take the cheap subband if possible. In the complementary
case the mass alone gives an increment on a larger rank budget. -/
theorem first (hb : 199/200 * (21/20) ≤ b)
    (hm : (m:ℝ) ≤ 10^29 * (√L)^3) : Outcome L x A := by
  rcases le_total (mass P B X) (√L) with hE|hE
  · exact h.sparse hb hE
  have hcap : 10^40 * (√L)^7 ≤ 10^40*L^4 :=
    (le_mul_of_one_le_right (by positivity) (large_log_scales h.hL).1).trans h.cap
  obtain ⟨y,hρ,hr,hctl⟩ := h.direct (first_rank_budget h.scale hm le_rfl) hcap
  exact h.finish hρ hr (gain_mass (θ := (1-1/10000)^2) (by norm_num) le_rfl le_rfl)
    (h.hw.high y.nonempty hE hctl)


/-- Second phase: the exponential target at the end of the first
phase already pays for the enlarged direct Chang rank. -/
theorem second (hb : 199/200 * exp (√L/1000) ≤ b)
    (hm : (m:ℝ) ≤ 10^29 * (√L)^3 * log L) : Outcome L x A := by
  obtain ⟨y,hρ,hr,hctl⟩ :=
    h.direct (second_rank_budget h.scale (large_log_scales h.hL).1 hm le_rfl) h.cap
  exact h.finish hρ hr
    (gain_second (by linarith only [hb] : 995/1000 * exp (√L/1000) ≤ b) le_rfl le_rfl)
    (h.hw.direct y.nonempty hctl)

/-- The final mass threshold allows the largest rank increment. -/
theorem heavy (hb : 199/200 * exp (√L*log L/1000) ≤ b)
    (hm : (m:ℝ) ≤ 10^26 * L^2) : Outcome L x A := by
  obtain ⟨y,hρ,hr,hctl⟩ := h.direct (heavy_rank_budget h.scale hm le_rfl) le_rfl
  exact h.finish hρ hr
    (gain_heavy (by linarith only [hb] : 995/1000 * exp (√L*log L/1000) ≤ b) le_rfl le_rfl)
    (h.hw.direct y.nonempty hctl)

end RegimeInput

end E160.Audit
end

#print axioms E160.Audit.RegimeInput.first
#print axioms E160.Audit.RegimeInput.second
#print axioms E160.Audit.RegimeInput.heavy

