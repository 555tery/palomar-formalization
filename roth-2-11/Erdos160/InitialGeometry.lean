module
public import Erdos160.DensityIncrement
public import Erdos160.OutcomeBridge

/-!
# Initial regular shrink and the two-density reduction

An initial-stage alternative on the same regions as the iteration. At
relative scale 10⁻¹²/d we regularize twice. Either the stopping or
immediate-gain clause of Outcome holds, or we construct a common translated
3-AP-free subset and retain all geometric input for the Fourier step.
-/

@[expose] public section

namespace E160.Audit

open Finset Real Erdos160

noncomputable section

variable {n : ℕ} [NeZero n] {x : Region n} {A : Finset (ZMod n)}

def initialScale (d : ℝ) : ℝ := 1/10^12/d

theorem initialScale_pos {d : ℝ} (hd : 1 ≤ d) : 0 < initialScale d := by
  have hd' : 0 < d := lt_of_lt_of_le zero_lt_one hd
  unfold initialScale
  positivity

theorem initialScale_small {d : ℝ} (hd : 1 ≤ d) : initialScale d ≤ 1 := by
  unfold initialScale
  rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one hd)]
  linarith

theorem initialScale_mul {d : ℝ} (hd : 1 ≤ d) : d * initialScale d = 1/10^12 := by
  have hd' := (lt_of_lt_of_le zero_lt_one hd).ne'
  unfold initialScale
  field_simp

theorem initial_scale_cost {d m : ℝ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    1 ≤ (initialScale d/2)^2 * shrink d m := by
  have hd' : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hm' : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hs : (0 : ℝ) < 2 * 10^12 * d := by positivity
  have h : initialScale d/2 = 1/(2 * 10^12 * d) := by unfold initialScale; ring
  rw [h, div_pow, one_pow, one_div, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hs), one_mul]
  have hdm : d ≤ d*m := by nlinarith
  have hpow : d^2 ≤ (d*m)^6 := by
    exact (pow_le_pow_left₀ hd'.le hdm 2).trans (pow_le_pow_right₀ (hd.trans hdm) (by decide))
  unfold shrink
  calc
    _ = (2 * 10^12)^2 * d^2 := by ring
    _ ≤ (10:ℝ)^120 * (d*m)^6 := mul_le_mul (by norm_num) hpow (sq_nonneg _) (by norm_num)

theorem initial_radius_cost {d m R r : ℝ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hR : 0 < R) (hr : (initialScale d/2)^2 * R ≤ r) : R ≤ r * shrink d m := by
  calc
    R ≤ 1 * R := by rw [one_mul]
    _ ≤ ((initialScale d/2)^2 * shrink d m) * R :=
      mul_le_mul_of_nonneg_right (initial_scale_cost hd hm) hR.le
    _ = (initialScale d/2)^2 * R * shrink d m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hr (shrink_pos hd hm).le

theorem initial_regular_count {Λ : Finset (Freq n)} {R u : ℝ} (hR : BohrRegular Λ R)
    (hu : 0 ≤ u) (hs : u ≤ 10 * initialScale (bohrRank Λ)) :
    ((cyclicBohr Λ ((1+u)*R)).card : ℝ) ≤
      (1+1/10000000) * (cyclicBohr Λ R).card := by
  have hd := one_le_bohrRank Λ
  have hh : 2048 * bohrRank Λ * |u| ≤ 1/10000000 := by
    rw [abs_of_nonneg hu]
    linarith only [mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ bohrRank Λ), initialScale_mul hd]
  rw [cyclicBohr_card, cyclicBohr_card]
  have hu' := le_trans (le_abs_self _) (hR.2 u (by linarith only [hh]))
  linarith only [hu', mul_le_mul_of_nonneg_right hh (bohr_card_pos Λ hR.1.le).le]

theorem initial_regular_shrink (Λ : Finset (Freq n)) {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, BohrRegular Λ r ∧ initialScale (bohrRank Λ)/2 * R ≤ r ∧
      r ≤ initialScale (bohrRank Λ) * R ∧ r ≤ R := by
  have hd := one_le_bohrRank Λ
  have hp := mul_pos (initialScale_pos hd) hR
  obtain ⟨v,hv,hr⟩ := bohr_regularize Λ hp
  have hle : v * (initialScale (bohrRank Λ) * R) ≤ initialScale (bohrRank Λ) * R :=
    mul_le_of_le_one_left hp.le (by linarith [hv.2])
  refine ⟨_,hr,?_,hle,hle.trans (mul_le_of_le_one_left hR.le (initialScale_small hd))⟩
  linarith only [hp,mul_le_mul_of_nonneg_right hv.1 hp.le]

/-- The nonterminal, nongain data handed to the moment argument. -/
structure InitialPrepared (x : Region n) (A : Finset (ZMod n)) where
  r : ℝ
  s : ℝ
  regular₁ : BohrRegular x.Λ r
  regular₂ : BohrRegular x.Λ s
  lower₁ : initialScale x.d/2 * x.ρ ≤ r
  lower₂ : initialScale x.d/2 * r ≤ s
  upper₁ : r ≤ initialScale x.d * x.ρ
  upper₂ : s ≤ initialScale x.d * r
  small₁ : r ≤ x.ρ
  small₂ : s ≤ r
  z : ZMod n
  A' : Finset (ZMod n)
  nonempty : A'.Nonempty
  subset : A' ⊆ cyclicBohr x.Λ r
  shifted : ∀ w ∈ A', w+z ∈ A
  free : ThreeAPFree (↑A' : Set (ZMod n))
  mass₁ : 9999/10000 * density A x.B ≤ density A' (cyclicBohr x.Λ r)
  mass₂ : 9999/10000 * density A x.B ≤ density (A' ∩ cyclicBohr x.Λ s) (cyclicBohr x.Λ s)
  size : 4 * ((cyclicBohr x.Λ r).card : ℝ) < (A'.card : ℝ)^2


theorem initial_gain {m r : ℝ} {z : ZMod n} (ha : A.Nonempty) (hm : 1 ≤ m)
    (hr : BohrRegular x.Λ r) (hs : r ≤ x.ρ) (hr' : (initialScale x.d/2)^2 * x.ρ ≤ r)
    (hp : (1+1/1000000) * density A x.B ≤ translatedDensity A (cyclicBohr x.Λ r) z) :
    Outcome m x A := by
  let y : Region n := ⟨x.Λ,r,hr,hs.trans x.small⟩
  apply outcome_of_translated (y := y) (z := z) ha (by linarith)
    (initial_radius_cost (one_le_bohrRank _) hm x.regular.1 hr')
  refine Or.inl ⟨hp,?_⟩
  have hm' : 0 < m := by linarith
  rw [show y.d = x.d by rfl,sub_self]
  positivity

theorem initial_stop {m r a : ℝ} (hm : 1 ≤ m)
    (hr : 0 < r) (hs : r ≤ x.ρ) (hr' : (initialScale x.d/2)^2 * x.ρ ≤ r)
    (ha : 9999/10000 * density A x.B ≤ a)
    (hstop : a^2 * (cyclicBohr x.Λ r).card ≤ 4) :
    Outcome m x A := by
  have hR := x.regular.1
  refine Or.inl ⟨r/x.ρ, a, div_pos hr hR, (div_le_one hR).mpr hs, ?_, ha, ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ hR, one_mul]
    exact initial_radius_cost (one_le_bohrRank _) hm hR hr'
  · rwa [div_mul_cancel₀ _ hR.ne', box_eq_cyclicBohr]

/-- Initial alternatives. The ambient rank cap and initial log-loss bound
are not needed at this point. -/
theorem initial_split {m : ℝ} (ha : A.Nonempty) (hA : A ⊆ x.B)
    (hf : ThreeAPFree (↑A : Set (ZMod n))) (hm : 1 ≤ m) :
    Outcome m x A ∨ Nonempty (InitialPrepared x A) := by
  have hd : 1 ≤ x.d := one_le_bohrRank _
  have hR := x.regular.1
  have hδ := initialScale_pos hd
  obtain ⟨r,hr,h₁,h₂,hrR⟩ := initial_regular_shrink x.Λ hR
  obtain ⟨s,hs,h₃,h₄,hsr⟩ := initial_regular_shrink x.Λ hr.1
  have hcost₂ : (initialScale x.d/2)^2 * x.ρ ≤ s := by
    rw [sq,mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ initialScale x.d/2)).trans h₃
  have hcost₁ := hcost₂.trans hsr
  have hreg := initial_regular_count x.regular hδ.le (by linarith only [hδ] : initialScale x.d ≤ 10 * initialScale x.d)
  have he : x.ρ+r ≤ (1+initialScale x.d)*x.ρ := by
    rw [add_mul, one_mul]
    exact add_le_add_right h₂ _
  obtain ⟨z,_,hg|hg|⟨hc₁,hc₂⟩⟩ := bohr_density_dichotomy (Λ := x.Λ) ha hA hs.1.le hsr he hreg
  · exact Or.inl (initial_gain ha hm hr hrR hcost₁ hg)
  · exact Or.inl (initial_gain ha hm hs (hsr.trans hrR) hcost₂ hg)
  let A' := translatedPart A (cyclicBohr x.Λ r) z
  have h₅ : 9999/10000 * density A x.B ≤ density A' (cyclicBohr x.Λ r) := by
    rw [show (9999:ℝ)/10000 = 1-1/10000 by norm_num]
    exact hc₁
  have h₆ : 9999/10000 * density A x.B ≤ density (A' ∩ cyclicBohr x.Λ s) (cyclicBohr x.Λ s) := by
    rw [show (9999:ℝ)/10000 = 1-1/10000 by norm_num, show A' ∩ cyclicBohr x.Λ s =
      translatedPart A (cyclicBohr x.Λ s) z from translatedPart_inter _ (cyclicBohr_mono _ hsr) _]
    exact hc₂
  by_cases hstop : density A' (cyclicBohr x.Λ r)^2 * (cyclicBohr x.Λ r).card ≤ 4
  · exact Or.inl (initial_stop hm hr.1 hrR hcost₁ h₅ hstop)
  have hsize := (density_stop_iff (A := A') (cyclicBohr_nonempty x.Λ hr.1.le)).mp (lt_of_not_ge hstop)
  have hne : A'.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0)] at hsize
    exact (not_lt.mpr (by positivity)) hsize
  refine Or.inr ⟨⟨r,s,hr,hs,h₁,h₃,h₂,h₄,hrR,hsr,z,A',hne,translatedPart_subset ..,
    ?_,translatedPart_free hf _ _,h₅,h₆,hsize⟩⟩
  intro w hw
  rw [add_comm]
  exact (mem_filter.mp hw).2


namespace InitialPrepared

variable (q : InitialPrepared x A)

def B₁ := cyclicBohr x.Λ q.r
def B₂ := cyclicBohr x.Λ q.s
def Bplus := cyclicBohr x.Λ ((1+10*initialScale x.d)*q.r)
def E := doubled q.B₂
def Eplus := doubled (cyclicBohr x.Λ ((1+2*initialScale x.d)*q.s))
def C := doubled (q.A' ∩ q.B₂)
def f := cyclicMu q.A' - cyclicMu q.Bplus

theorem E_nonempty : q.E.Nonempty := (cyclicBohr_nonempty x.Λ q.regular₂.1.le).image _

theorem Eplus_nonempty : q.Eplus.Nonempty := by
  have hδ := initialScale_pos (one_le_bohrRank x.Λ)
  have hs := q.regular₂.1
  unfold Eplus Region.d
  exact (cyclicBohr_nonempty _ (by positivity)).image _

theorem C_neg {w : ZMod n} (hw : w ∈ q.C) : -w ∈ q.E := by
  apply doubled_cyclicBohr_neg
  exact doubled_mono (inter_subset_right (s₁ := q.A')) hw

theorem mu_real (u : ZMod n) : (q.f u).im = 0 := by
  simp [f,cyclicMu]

theorem mass {m : ℝ} (hodd : Odd n) (ha : A.Nonempty)
    (hlog : log (2 / density A x.B) ≤ m) :
    exp (-m)/2 ≤ (q.C.card : ℝ) / q.E.card := by
  have hp := x.density_pos ha
  have h := (log_le_iff_le_exp (by positivity : 0 < 2 / density A x.B)).mp hlog
  have h' : exp (-m)/2 ≤ 9999/10000*density A x.B := by
    rw [exp_neg, inv_eq_one_div, show 1 / exp m / 2 = 1/(exp m * 2) by ring]
    rw [div_le_iff₀ (by positivity)] at h ⊢
    linarith
  exact h'.trans (q.mass₂.trans (doubled_relative_density hodd q.A' q.B₂).symm.le)

theorem Bplus_small : 999 * (q.Bplus.card : ℝ) ≤ 1000 * q.B₁.card := by
  have hδ := initialScale_pos (one_le_bohrRank x.Λ)
  have h := initial_regular_count q.regular₁ (u := 10 * initialScale x.d)
    (by unfold Region.d; positivity) le_rfl
  change (q.Bplus.card:ℝ) ≤ (1+1/10000000) * q.B₁.card at h
  linarith only [h,Nat.cast_nonneg (α := ℝ) q.B₁.card]

theorem buffered : q.r+4*q.s ≤ (1+10*initialScale x.d)*q.r := by
  linarith only [q.upper₂, q.regular₂.1]

theorem obstruction (w : ZMod n) (hw : w ∈ q.C) :
    1/2 ≤ ‖(cyclicBeta q.B₁ : ℂ) * cyclicConv q.f q.f w‖ := by
  have hr : q.r+2*q.s ≤ (1+10*initialScale x.d)*q.r :=
    by linarith only [q.buffered,q.regular₂.1]
  have hc : 3 * (q.Bplus.card : ℝ) ≤ 4 * q.B₁.card :=
    by linarith only [q.Bplus_small, Nat.cast_nonneg (α := ℝ) q.B₁.card]
  have hm := inter_eq_left.mpr q.subset
  have hh := initial_bohr_obstruction q.free q.small₂ hr (by rw [hm];exact q.size) hc hw
  rw [hm] at hh
  exact hh

theorem corr {H : Finset (ZMod n)} (hHE : H ⊆ q.E) {u v : ZMod n} (hu : u ∈ H) (hv : v ∈ H) :
    |Sifting.phi q.A' (density q.A' q.B₁) u v -
      (1 + ((cyclicBeta q.B₁ : ℂ) * cyclicCorr q.f q.f (u-v)).re)| ≤ 1 / 1000 := by
  apply initial_bohr_correlation q.nonempty q.subset
    (hHE.trans (doubled_cyclicBohr_subset x.Λ q.s))
    (mul_nonneg (by norm_num) q.regular₂.1.le) _ q.Bplus_small hu hv
  linarith only [q.buffered]

theorem envelope (hodd : Odd n) {H : Finset (ZMod n)} (hH : H.Nonempty)
    (hHS : H ⊆ doubled (cyclicBohr x.Λ (initialScale x.d * q.s))) (w : ZMod n) :
    (cyclicMu q.E w).re ≤
      2 * (cyclicConv (cyclicMu q.Eplus) (cyclicCorr (cyclicMu H) (cyclicMu H)) w).re := by
  have hd : 1 ≤ x.d := one_le_bohrRank _
  have hδ := initialScale_pos hd
  have hs := q.regular₂.1
  have hreg := initial_regular_count q.regular₂ (u := 2*initialScale x.d)
    (by positivity) (show 2*initialScale x.d ≤ 10*initialScale x.d by linarith only [hδ])
  apply doubled_bohr_mu_envelope hodd hH hHS hs.le (by positivity) _ _ w
  · linarith only [hreg,Nat.cast_nonneg (α := ℝ) (cyclicBohr x.Λ q.s).card]
  · linarith

end InitialPrepared
end
end E160.Audit

#print axioms E160.Audit.initial_split
#print axioms E160.Audit.InitialPrepared.mass
#print axioms E160.Audit.InitialPrepared.obstruction
#print axioms E160.Audit.InitialPrepared.corr
#print axioms E160.Audit.InitialPrepared.envelope

