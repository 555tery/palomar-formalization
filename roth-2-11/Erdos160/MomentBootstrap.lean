module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

/-!
# Moment bootstrap for the initial pair

After bounding a single moment of the balanced autocorrelation and proving
all its moments nonnegative, retain one binomial term. All sums use explicit
weights; there is no assumption of uniformity.
-/

@[expose] public section

namespace Erdos160

open Finset
open scoped BigOperators

variable {ι : Type*}

theorem binomial_moment {s : Finset ι} (w f : ι → ℝ) (r p : ℕ)
    (hpr : p ≤ r) (hpos : ∀ j ≤ r, 0 ≤ ∑ i ∈ s, w i * f i ^ j) :
    (r.choose p : ℝ) * (∑ i ∈ s, w i * f i ^ p) ≤
      ∑ i ∈ s, w i * (f i + 1) ^ r := by
  have hex : (∑ i ∈ s, w i * (f i + 1) ^ r) =
      ∑ j ∈ range (r+1), (r.choose j : ℝ) * (∑ i ∈ s, w i * f i ^ j) := by
    simp_rw [add_pow, one_pow, mul_one, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    ring
  rw [hex]
  apply single_le_sum (f := fun j => (r.choose j : ℝ) * (∑ i ∈ s, w i * f i ^ j))
  · intro j hj
    exact mul_nonneg (Nat.cast_nonneg _) (hpos j (by simpa using mem_range.mp hj))
  · exact mem_range.mpr (by omega)

theorem choose_sixteen_lower (p : ℕ) :
    (15 : ℝ) ^ p ≤ ((16*p).choose p : ℝ) := by
  have h := Nat.pow_le_choose (α := ℝ) p (16*p)
  have hc : 0 < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
  have hf : (p.factorial : ℝ) ≤ p^p := by
    exact_mod_cast Nat.factorial_le_pow p
  have he : (15 : ℝ) * p ≤ (↑(16*p+1-p) : ℝ) := by
    exact_mod_cast (show 15*p ≤ 16*p+1-p by omega)
  have hp0 : 0 ≤ (15 : ℝ)^p := by positivity
  apply le_trans ?_ h
  apply (le_div_iff₀ hc).mpr
  calc
    (15 : ℝ)^p * p.factorial ≤ (15 : ℝ)^p * (p : ℝ)^p :=
      mul_le_mul_of_nonneg_left hf hp0
    _ = (15*(p:ℝ))^p := (mul_pow ..).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) he p

theorem initial_moment_gain {s : Finset ι} (w f : ι → ℝ) (p : ℕ)
    (hpos : ∀ j ≤ 16*p, 0 ≤ ∑ i ∈ s, w i * f i ^ j)
    (hbig : (1/4:ℝ)^p ≤ ∑ i ∈ s, w i * f i ^ p) :
    (15/4:ℝ)^p ≤ ∑ i ∈ s, w i * (f i + 1) ^ (16*p) := by
  rw [div_pow]
  calc
    (15 : ℝ)^p / 4^p = (15 : ℝ)^p * (1/4)^p := by simp only [div_eq_mul_inv, one_mul, inv_pow]
    _ ≤ ((16*p).choose p : ℝ) * (∑ i ∈ s, w i * f i ^ p) :=
      mul_le_mul (choose_sixteen_lower p) hbig (by positivity) (Nat.cast_nonneg _)
    _ ≤ _ := binomial_moment w f (16*p) p (by omega) hpos


/-- Converts the binomial lower bound into a moment of the actual
nonnegative density. Avoids using any measure-specific norm inequality. -/
theorem approximate_initial_moment {s : Finset ι} (w f phi : ι → ℝ) (p : ℕ)
    (hp : 2 ≤ p) (hw : ∀ i ∈ s, 0 ≤ w i) (hsize : ∑ i ∈ s, w i = 1)
    (hp0 : ∀ i ∈ s, 0 ≤ phi i)
    (hApprox : ∀ i ∈ s, |phi i - (f i+1)| ≤ 1/1000)
    (hpos : ∀ j ≤ 16*p, 0 ≤ ∑ i ∈ s, w i * f i ^ j)
    (hbig : (1/4:ℝ)^p ≤ ∑ i ∈ s, w i * f i ^ p) :
    (27/25:ℝ)^(16*p) ≤ ∑ i ∈ s, w i * phi i ^ (16*p) := by
  let U := ∑ i ∈ s, w i * phi i ^ (16*p)
  have hbound : (15/4:ℝ)^p ≤ ((1001/1000:ℝ)^16)^p * (1+U) := by
    refine (initial_moment_gain w f p hpos hbig).trans ?_
    have hpt (i : ι) (hi : i ∈ s) :
        (f i+1)^(16*p) ≤ (1001/1000:ℝ)^(16*p) * (1+phi i^(16*p)) := by
      have hh : |f i+1| ≤ phi i + 1/1000 := by
        have h := abs_sub_abs_le_abs_sub (f i+1) (phi i)
        rw [abs_sub_comm, abs_of_nonneg (hp0 i hi)] at h
        linarith [hApprox i hi]
      by_cases h : phi i ≤ 1
      · calc
          _ ≤ |f i+1|^(16*p) := by rw [← abs_pow]; exact le_abs_self _
          _ ≤ (1001/1000:ℝ)^(16*p) := pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
          _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (hp0 i hi) (16*p)])
      · have ht : 1 ≤ phi i := le_of_lt (lt_of_not_ge h)
        calc
          _ ≤ |f i+1|^(16*p) := by rw [← abs_pow]; exact le_abs_self _
          _ ≤ ((1001/1000:ℝ) * phi i)^(16*p) :=
            pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
          _ = (1001/1000:ℝ)^(16*p) * phi i^(16*p) := mul_pow .. 
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [← pow_mul]
    calc
      _ ≤ ∑ i ∈ s, w i * ((1001/1000:ℝ)^(16*p) * (1+phi i^(16*p))) :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hpt i hi) (hw i hi)
      _ = _ := by
        simp_rw [mul_left_comm (w _) ((1001/1000:ℝ)^(16*p)), ← mul_sum, mul_add, mul_one, sum_add_distrib,
          hsize, U]
        ring
  have hbase : (73/20:ℝ) * (1001/1000:ℝ)^16 ≤ 15/4 := by norm_num
  have hh : (73/20:ℝ)^p ≤ 1+U := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((1001/1000:ℝ)^16)^p by positivity)
    rw [← mul_pow, mul_comm ((1001/1000:ℝ)^16)]
    exact (pow_le_pow_left₀ (by positivity) hbase p).trans hbound
  have hB : (27/25:ℝ)^16 ≤ 7/2 := by norm_num
  suffices hh' : (7/2:ℝ)^p + 1 ≤ (73/20:ℝ)^p by
    rw [pow_mul]
    linarith [pow_le_pow_left₀ (show (0:ℝ) ≤ (27/25)^16 by positivity) hB p]
  obtain ⟨j, rfl⟩ : ∃ j, p = j+2 := ⟨p-2, by omega⟩
  rw [pow_add, pow_add]
  have hmono : (7/2:ℝ)^j ≤ (73/20:ℝ)^j :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hone : (1:ℝ) ≤ (7/2:ℝ)^j := one_le_pow₀ (by norm_num)
  nlinarith


/-- Two powers of the small-point margin fit a loss of exp(-L)/4. -/
theorem small_density_power {L : ℕ} (hL : 4 ≤ L) :
    (1/4:ℝ)^(2*L) ≤ (Real.exp (-(L:ℝ))/4) * (1/2:ℝ)^(2*L) := by
  have hp : (0:ℝ) < (1/2)^(2*L) := by positivity
  have h40 : (4:ℝ) ≤ L := by exact_mod_cast hL
  have hloglo : (69/100:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hloghi : Real.log 2 ≤ (7/10:ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog : Real.log ((1/2:ℝ)^(2*L)) ≤ Real.log (Real.exp (-(L:ℝ))/4) := by
    rw [Real.log_pow, Real.log_div (Real.exp_ne_zero _) (by norm_num), Real.log_exp,
      Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub,
      show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    push_cast
    nlinarith [mul_nonneg (show (0:ℝ) ≤ L by positivity) (sub_nonneg.mpr hloglo)]
  have he := (Real.log_le_log_iff hp (show (0:ℝ) < Real.exp (-(L:ℝ))/4 by positivity)).mp hlog
  rw [show (1/4:ℝ) = (1/2)*(1/2) by norm_num, mul_pow]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right he hp.le

/-- A set of weighted mass at least exp(-L)/2 where |g|≥1/2 produces
a large even moment; after dividing by 2, the output dominates 4^{-2L}. -/
theorem initial_even_moment_on_set {s C : Finset ι} (hC : C ⊆ s)
    (w g : ι → ℝ) (L : ℕ) (hL : 4 ≤ L)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hcg : ∀ i ∈ C, (1/2:ℝ) ≤ |g i|)
    (hMass : Real.exp (-(L:ℝ))/2 ≤ ∑ i ∈ C, w i) :
    (1/4:ℝ)^(2*L) ≤ (∑ i ∈ s, w i * g i ^ (2*L))/2 := by
  have hP (i : ι) : 0 ≤ g i ^ (2*L) := (show Even (2*L) from ⟨L, by omega⟩).pow_nonneg _
  have hpoint (i : ι) (hi : i ∈ C) : (1/2:ℝ)^(2*L) ≤ g i ^ (2*L) := by
    rw [← abs_of_nonneg (hP i), abs_pow]
    exact pow_le_pow_left₀ (by norm_num) (hcg i hi) _
  have hlow : (Real.exp (-(L:ℝ))/2) * (1/2:ℝ)^(2*L) ≤ ∑ i ∈ s, w i * g i ^ (2*L) := by
    calc
      _ ≤ (∑ i ∈ C, w i) * (1/2:ℝ)^(2*L) := mul_le_mul_of_nonneg_right hMass (by positivity)
      _ = ∑ i ∈ C, w i * (1/2:ℝ)^(2*L) := by rw [sum_mul]
      _ ≤ ∑ i ∈ C, w i * g i ^ (2*L) :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hpoint i hi) (hw i (hC hi))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hC (fun i hi _ => mul_nonneg (hw i hi) (hP i))
  have hs := small_density_power hL
  linarith only [hs, hlow]

end Erdos160

#print axioms Erdos160.initial_moment_gain
#print axioms Erdos160.approximate_initial_moment
#print axioms Erdos160.initial_even_moment_on_set
