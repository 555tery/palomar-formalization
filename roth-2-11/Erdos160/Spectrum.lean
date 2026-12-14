module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-!
# Quantitative estimates for the spectral split in Erdős 160

Coefficient-level inequalities used in §5 of the candidate proof.
They do not construct a Bohr set or prove the density increment.
-/

@[expose] public section

open scoped BigOperators

namespace Erdos160

variable {I : Type*}

/-- Sum of complex coefficients on a finite set with a pointwise upper bound. -/
theorem sum_norm_mul_le_of_bound (s : Finset I) (a b : I → ℂ) (M B : ℝ)
    (hM : 0 ≤ M) (ha : ∀ i ∈ s, ‖a i‖ ≤ M)
    (hb : ∑ i ∈ s, ‖b i‖ ≤ B) :
    ‖∑ i ∈ s, a i * b i‖ ≤ M * B := by
  calc
    ‖∑ i ∈ s, a i * b i‖ ≤ ∑ i ∈ s, ‖a i * b i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ s, M * ‖b i‖ := by
      exact Finset.sum_le_sum (fun i hi => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (ha i hi) (norm_nonneg _))
    _ = M * ∑ i ∈ s, ‖b i‖ := by rw [Finset.mul_sum]
    _ ≤ M * B := mul_le_mul_of_nonneg_left hb hM

/-- Ten autocorrelations suppress the low spectrum by at least 2^20. -/
theorem low_spectrum_twenty (s : Finset I) (a b : I → ℂ) (B : ℝ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1 / 2)
    (hb : ∑ i ∈ s, ‖b i‖ ≤ B) :
    ‖∑ i ∈ s, a i ^ 20 * b i‖ ≤ (1 / 2 : ℝ)^20 * B := by
  apply sum_norm_mul_le_of_bound s (fun i => a i ^ 20) b _ B (by positivity) ?_ hb
  intro i hi
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (ha i hi) 20

/-- Fourier averaging changes the retained mass by at most τ times its total variation. -/
theorem retained_spectrum_perturbation (s : Finset I) (a b : I → ℂ) (τ B : ℝ)
    (hτ : 0 ≤ τ) (ha : ∀ i ∈ s, ‖a i - 1‖ ≤ τ)
    (hb : ∑ i ∈ s, ‖b i‖ ≤ B) :
    ‖(∑ i ∈ s, a i * b i) - (∑ i ∈ s, b i)‖ ≤ τ * B := by
  rw [← Finset.sum_sub_distrib]
  simpa only [sub_mul, one_mul] using
    sum_norm_mul_le_of_bound s (fun i => a i - 1) b τ B hτ ha hb

/-- Sparse branch: small third multiplier on a bounded-mass band costs at most η. -/
theorem small_weight_drop (s : Finset I) (w u v : I → ℝ) (T η : ℝ)
    (hT : 0 < T) (hη : 0 ≤ η)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hu : ∀ i ∈ s, u i ≤ η / T)
    (hv0 : ∀ i ∈ s, 0 ≤ v i) (hv1 : ∀ i ∈ s, v i ≤ 1)
    (hs : ∑ i ∈ s, w i ≤ T) :
    ∑ i ∈ s, (w i * u i * v i) ≤ η := by
  calc
    ∑ i ∈ s, (w i * u i * v i) ≤ ∑ i ∈ s, ((η/T) * w i) := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        w i * u i * v i ≤ (w i * (η/T)) * v i :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu i hi) (hw i hi)) (hv0 i hi)
        _ ≤ (w i * (η/T)) * 1 := mul_le_mul_of_nonneg_left (hv1 i hi) (mul_nonneg (hw i hi) (div_nonneg hη hT.le))
        _ = (η/T) * w i := by ring
    _ = (η/T) * (∑ i ∈ s, w i) := by rw [Finset.mul_sum]
    _ ≤ (η/T) * T := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = η := by field_simp


/-- Two self-energies bound the mixed Fourier mass by the same budget. -/
theorem mixed_mass_le (s : Finset I) (w u v : I → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hu : ∑ i ∈ s, w i * u i ^ 2 ≤ B)
    (hv : ∑ i ∈ s, w i * v i ^ 2 ≤ B) :
    ∑ i ∈ s, w i * u i * v i ≤ B := by
  have hn : 0 ≤ ∑ i ∈ s, w i * v i ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hc : (∑ i ∈ s, w i * u i * v i) ^ 2 ≤
      (∑ i ∈ s, w i * u i ^ 2) * (∑ i ∈ s, w i * v i ^ 2) := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
      (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) ?_
    intro i hi
    exact le_of_eq (by ring)
  have hh : (∑ i ∈ s, w i * u i * v i) ^ 2 ≤ B ^ 2 := by
    rw [pow_two B]
    exact hc.trans (mul_le_mul hu hv hn hB)
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < (∑ i ∈ s, w i * u i * v i) + B by linarith)]

end Erdos160

#print axioms Erdos160.low_spectrum_twenty
#print axioms Erdos160.retained_spectrum_perturbation
#print axioms Erdos160.small_weight_drop
#print axioms Erdos160.mixed_mass_le
