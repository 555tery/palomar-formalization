module

public import Erdos160.CyclicFourier
public import Erdos160.Spectrum

/-!
# Recover a density increment from quantitative Fourier data

Bounds are about actual normalized convolutions on finite cyclic groups.
The discovery of the regular Bohr set having these Fourier data is separate.
-/

@[expose] public section

open scoped BigOperators

namespace Erdos160
open Finset

variable {N : ℕ} [NeZero N]
noncomputable section

/-- A nonnegative real-valued density of integral 1 for normalized Haar measure. -/
def HaarProbability (w : ZMod N → ℂ) : Prop :=
  (∀ x, 0 ≤ (w x).re ∧ (w x).im = 0) ∧ cyclicHat w 0 = 1

theorem haar_mass (w : ZMod N → ℂ) (hw : HaarProbability w) :
    (N : ℝ)⁻¹ * (∑ x, (w x).re) = 1 := by
  have hh := hw.2
  rw [cyclicHat_zero] at hh
  have hh' := congrArg Complex.re hh
  simp only [Complex.mul_re, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum, Complex.one_re] at hh'
  exact hh'

theorem haar_conv_le {f w : ZMod N → ℂ} {M : ℝ} (hw : HaarProbability w)
    (hf : ∀ x, (f x).re ≤ M) (x : ZMod N) : (cyclicConv w f x).re ≤ M := by
  have hn : 0 ≤ (N : ℝ)⁻¹ := by positivity
  simp only [cyclicConv, countingConv, Complex.mul_re, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum]
  calc
    (N : ℝ)⁻¹ * (∑ y, ((w y).re * (f (x-y)).re - (w y).im * (f (x-y)).im)) ≤
      (N : ℝ)⁻¹ * (∑ y, ((w y).re * M)) := by
      apply mul_le_mul_of_nonneg_left _ hn
      apply sum_le_sum
      intro y _
      rw [(hw.1 y).2, zero_mul, sub_zero]
      exact mul_le_mul_of_nonneg_left (hf _) (hw.1 y).1
    _ = M := by rw [← sum_mul, ← mul_assoc, haar_mass w hw, one_mul]

theorem haar_conv {f g : ZMod N → ℂ} (hf : HaarProbability f) (hg : HaarProbability g) :
    HaarProbability (cyclicConv f g) := by
  refine ⟨?_, by rw [cyclicHat_conv, hf.2, hg.2, mul_one]⟩
  intro x
  have hRe (y : ZMod N) : 0 ≤ (f y).re * (g (x-y)).re :=
    mul_nonneg (hf.1 y).1 (hg.1 _).1
  constructor
  · simp only [cyclicConv, countingConv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum,
      fun y => (hf.1 y).2]
    exact mul_nonneg (by positivity) (sum_nonneg fun y _ => hRe y)
  · simp only [cyclicConv, countingConv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, add_zero,
      Complex.im_sum, fun y => (hf.1 y).2, fun y => (hg.1 y).2, sum_const_zero]

theorem exists_re_peak_of_smoothed {f w : ZMod N → ℂ}
    (hw : HaarProbability w) {M : ℝ} (hM : M ≤ (cyclicConv w f 0).re) :
    ∃ x, M ≤ (f x).re := by
  obtain ⟨x, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod N)) (fun y => (f y).re)
    ⟨0, Finset.mem_univ _⟩
  exact ⟨x, hM.trans (haar_conv_le hw (fun y => hmax y (mem_univ _)) 0)⟩

/-- A probability density attains at least its normalized second moment. -/
theorem exists_density_peak_second_moment {f : ZMod N → ℂ} (hf : HaarProbability f) :
    ∃ x, (N : ℝ)⁻¹ * (∑ y, Complex.normSq (f y)) ≤ (f x).re := by
  obtain ⟨x, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod N)) (fun y => (f y).re)
    ⟨0, Finset.mem_univ _⟩
  refine ⟨x, ?_⟩
  calc
    _ ≤ (N : ℝ)⁻¹ * (∑ y, (f y).re * (f x).re) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro y hy
      rw [Complex.normSq_apply, (hf.1 y).2, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (hmax y hy) (hf.1 y).1
    _ = _ := by rw [← sum_mul, ← mul_assoc, haar_mass f hf, one_mul]

/-- The large-spectrum branch, in actual cyclic Fourier coordinates. -/
theorem high_mass_increment (f g : ZMod N → ℂ) (S : Finset (ZMod N))
    (hf : HaarProbability f) (hg : HaarProbability g)
    {t B : ℝ} (ht : 0 ≤ t) (hS : ∀ k ∈ S, t ≤ Complex.normSq (cyclicHat g k))
    (hB : B ≤ ∑ k ∈ S, Complex.normSq (cyclicHat f k)) :
    ∃ x, t * B ≤ (cyclicConv f g x).re := by
  obtain ⟨x, hx⟩ := exists_density_peak_second_moment (haar_conv hf hg)
  rw [cyclic_parseval_conv] at hx
  refine ⟨x, le_trans ?_ hx⟩
  calc
    t * B ≤ t * ∑ k ∈ S, Complex.normSq (cyclicHat f k) := mul_le_mul_of_nonneg_left hB ht
    _ = ∑ k ∈ S, t * Complex.normSq (cyclicHat f k) := by rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ S, Complex.normSq (cyclicHat f k) * Complex.normSq (cyclicHat g k) := by
      apply sum_le_sum
      intro k hk
      rw [mul_comm t]
      exact mul_le_mul_of_nonneg_left (hS k hk) (Complex.normSq_nonneg _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))


/-- Fourier multiplier of a probability density is in the complex unit disc. -/
theorem haar_hat_norm_le {w : ZMod N → ℂ} (hw : HaarProbability w) (k : ZMod N) :
    ‖cyclicHat w k‖ ≤ 1 := by
  have hn : ‖(N : ℂ)⁻¹‖ = (N : ℝ)⁻¹ := by simp
  rw [cyclicHat, norm_mul, hn, ZMod.dft_apply]
  calc
    (N : ℝ)⁻¹ * ‖∑ x, ZMod.stdAddChar (-(x*k)) • w x‖ ≤
      (N : ℝ)⁻¹ * (∑ x, ‖ZMod.stdAddChar (-(x*k)) • w x‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = 1 := by
      simp only [smul_eq_mul, norm_mul, AddChar.norm_apply, one_mul]
      have hpoint (x) : ‖w x‖ = (w x).re := by
        have hreal : ((w x).re : ℂ) = w x := Complex.ext (by simp) (by simp [(hw.1 x).2])
        conv_lhs => rw [← hreal]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw.1 x).1]
      simp_rw [hpoint]
      exact haar_mass w hw

/-- Average with w, bounding changes by τ on a retained spectrum and 2 on
its complement. All Fourier transforms are normalized as in the proof. -/
theorem smoothing_perturbation (w f : ZMod N → ℂ) (S : Finset (ZMod N)) (τ B tail : ℝ)
    (hw : HaarProbability w) (hτ : 0 ≤ τ)
    (hS : ∀ k ∈ S, ‖cyclicHat w k - 1‖ ≤ τ)
    (hB : ∑ k ∈ S, ‖cyclicHat f k‖ ≤ B)
    (htail : ∑ k ∈ Sᶜ, ‖cyclicHat f k‖ ≤ tail) :
    ‖cyclicConv w f 0 - f 0‖ ≤ τ * B + 2 * tail := by
  rw [cyclic_inversion (cyclicConv w f) 0, cyclic_inversion f 0]
  simp only [mul_zero, AddChar.map_zero_eq_one, one_mul, cyclicHat_conv]
  rw [← Finset.sum_add_sum_compl S, ← Finset.sum_add_sum_compl S]
  have hA := retained_spectrum_perturbation S (cyclicHat w) (cyclicHat f) τ B hτ hS hB
  have hC := retained_spectrum_perturbation Sᶜ (cyclicHat w) (cyclicHat f) 2 tail
    (by norm_num) (fun k _ => calc
      ‖cyclicHat w k - 1‖ ≤ ‖cyclicHat w k‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith [haar_hat_norm_le hw k]) htail
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add hA hC)

theorem haar_corr_self {w : ZMod N → ℂ} (hw : HaarProbability w) :
    HaarProbability (cyclicCorr w w) := by
  apply haar_conv hw
  constructor
  · intro x
    exact ⟨by simpa using (hw.1 (-x)).1, by simp [(hw.1 (-x)).2]⟩
  · rw [cyclicHat_star_rev, hw.2, star_one]

/-- Comparison of two convolution kernels after evaluating a nonnegative function. -/
theorem envelope_conv {a b f : ZMod N → ℂ} {B : ℝ} (x : ZMod N)
    (ha : ∀ y, (a y).im = 0) (hb : ∀ y, (b y).im = 0)
    (hf : ∀ y, 0 ≤ (f y).re)
    (h : ∀ y, (a y).re ≤ B * (b y).re) :
    (cyclicConv a f x).re ≤ B * (cyclicConv b f x).re := by
  simp only [cyclicConv, countingConv, Complex.mul_re, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum,
    ha, hb]
  rw [mul_left_comm B]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro y _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h y) (hf _)

/-- The Fourier moment comparison survives averaging on a set covered by a
smoothed envelope. This is the initial §1 Fourier-to-sift analytic bridge.
The envelope is stated as a pointwise inequality of actual kernels. -/
theorem covered_moment {f w e ePlus : ZMod N → ℂ} (p : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hw : HaarProbability w) (he : HaarProbability e) (hPlus : HaarProbability ePlus)
    (hpos : ∀ x, 0 ≤ (cyclicConv f f x ^ (p+1)).re)
    (henv : ∀ x, (e x).re ≤ B * (cyclicConv ePlus (cyclicCorr w w) x).re) :
    (cyclicConv e (fun x => cyclicConv f f x ^ (p+1)) 0).re ≤
      B * (cyclicConv (fun x => cyclicCorr f f x ^ (p+1)) (cyclicCorr w w) 0).re := by
  let F : ZMod N → ℂ := fun x => cyclicConv f f x ^ (p+1)
  let V : ZMod N → ℂ := cyclicCorr w w
  have he' := haar_conv hPlus (haar_corr_self hw)
  have hc : ∀ x, (cyclicConv V F x).re ≤
      (cyclicConv (fun x => cyclicCorr f f x ^ (p+1)) V 0).re := by
    intro x
    rw [cyclicConv_comm V F]
    exact (Complex.re_le_norm _).trans (cyclic_moment_domination f w p x)
  calc
    (cyclicConv e F 0).re ≤ B * (cyclicConv (cyclicConv ePlus V) F 0).re :=
      envelope_conv 0 (fun x => (he.1 x).2) (fun x => (he'.1 x).2) hpos henv
    _ ≤ _ := by
      rw [cyclicConv_assoc]
      exact mul_le_mul_of_nonneg_left (haar_conv_le hPlus hc 0) hB

end
end Erdos160

#print axioms Erdos160.exists_re_peak_of_smoothed
#print axioms Erdos160.high_mass_increment
#print axioms Erdos160.smoothing_perturbation
#print axioms Erdos160.covered_moment
