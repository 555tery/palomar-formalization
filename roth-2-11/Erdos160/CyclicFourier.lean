module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.Normed.Ring.Finite
public import Mathlib.Tactic

/-!
# Normalized cyclic Fourier convolution

The conventions match the candidate: normalized sums on the cyclic group,
and an unnormalized sum over the frequency variable in inversion.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ZMod

namespace Erdos160

open Finset

variable {N : ℕ} [NeZero N]

def countingConv (f g : ZMod N → ℂ) (x : ZMod N) : ℂ :=
  ∑ y, f y * g (x-y)

def cyclicConv (f g : ZMod N → ℂ) (x : ZMod N) : ℂ :=
  (N : ℂ)⁻¹ * countingConv f g x

def cyclicHat (f : ZMod N → ℂ) (k : ZMod N) : ℂ :=
  (N : ℂ)⁻¹ * 𝓕 f k

theorem dft_countingConv (f g : ZMod N → ℂ) (k : ZMod N) :
    𝓕 (countingConv f g) k = 𝓕 f k * 𝓕 g k := by
  simp only [ZMod.dft_apply, smul_eq_mul, countingConv, mul_sum, sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro y _
  refine Fintype.sum_equiv (Equiv.subRight y) _ _ ?_
  intro x
  change ZMod.stdAddChar (-(x*k)) * (f y * g (x-y)) =
    ZMod.stdAddChar (-(y*k)) * f y * (ZMod.stdAddChar (-((x-y)*k)) * g (x-y))
  have hr : -(x*k) = -(y*k) + -((x-y)*k) := by ring
  rw [hr, AddChar.map_add_eq_mul]
  ring

theorem cyclicHat_conv (f g : ZMod N → ℂ) (k : ZMod N) :
    cyclicHat (cyclicConv f g) k = cyclicHat f k * cyclicHat g k := by
  have he : cyclicConv f g = (N : ℂ)⁻¹ • countingConv f g := rfl
  rw [he]
  simp only [cyclicHat, map_smul, Pi.smul_apply, smul_eq_mul]
  rw [dft_countingConv]
  ring

theorem cyclic_inversion (f : ZMod N → ℂ) (x : ZMod N) :
    f x = ∑ k, ZMod.stdAddChar (k*x) * cyclicHat f k := by
  have h := congrFun ((ZMod.dft (N := N) (E := ℂ)).symm_apply_apply f) x
  rw [ZMod.invDFT_apply] at h
  simp only [cyclicHat, smul_eq_mul] at h ⊢
  rw [← h, mul_sum]
  exact sum_congr rfl fun _ _ => by ring


/-- Fourier transform of the conjugate-reflected function. -/
theorem cyclicHat_star_rev (f : ZMod N → ℂ) (k : ZMod N) :
    cyclicHat (fun x => star (f (-x))) k = star (cyclicHat f k) := by
  simp only [cyclicHat, ZMod.dft_apply, smul_eq_mul, star_mul', star_inv₀, star_natCast]
  congr 1
  rw [star_sum]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ ?_
  intro x
  change ZMod.stdAddChar (-(x*k)) * star (f (-x)) =
    star (ZMod.stdAddChar (-((-x)*k)) * f (-x))
  rw [star_mul']
  have hp : -(-x*k) = x*k := by ring
  rw [hp]
  exact congrArg (fun z : ℂ => z * star (f (-x)))
    (AddChar.map_neg_eq_conj ZMod.stdAddChar (x*k))

def cyclicCorr (f g : ZMod N → ℂ) : ZMod N → ℂ :=
  cyclicConv f (fun x => star (g (-x)))

theorem cyclicHat_corr (f g : ZMod N → ℂ) (k : ZMod N) :
    cyclicHat (cyclicCorr f g) k = cyclicHat f k * star (cyclicHat g k) := by
  rw [cyclicCorr, cyclicHat_conv, cyclicHat_star_rev]

/-- In particular, the coefficients of a self-correlation are nonnegative reals. -/
theorem cyclicHat_selfCorr (f : ZMod N → ℂ) (k : ZMod N) :
    ∃ a : ℝ, 0 ≤ a ∧ cyclicHat (cyclicCorr f f) k = (a : ℂ) := by
  refine ⟨Complex.normSq (cyclicHat f k), Complex.normSq_nonneg _, ?_⟩
  rw [cyclicHat_corr]
  exact Complex.mul_conj _

def cyclicSynth (a : ZMod N → ℂ) (x : ZMod N) : ℂ :=
  ∑ k, ZMod.stdAddChar (k*x) * a k

theorem cyclicSynth_hat (f : ZMod N → ℂ) : cyclicSynth (cyclicHat f) = f :=
  funext fun _ => (cyclic_inversion f _).symm

theorem cyclicSynth_injective : Function.Injective (cyclicSynth (N := N)) := by
  intro f g h
  apply (ZMod.dft (N := N) (E := ℂ)).symm.injective
  funext x
  simp only [ZMod.invDFT_apply, smul_eq_mul]
  rw [← cyclicSynth, ← cyclicSynth, h]

theorem cyclicSynth_countingConv (f g : ZMod N → ℂ) (k : ZMod N) :
    cyclicSynth (countingConv f g) k = cyclicSynth f k * cyclicSynth g k := by
  simp only [cyclicSynth, countingConv, mul_sum, sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro y _
  refine Fintype.sum_equiv (Equiv.subRight y) _ _ ?_
  intro x
  change ZMod.stdAddChar (x*k) * (f y * g (x-y)) =
    ZMod.stdAddChar (y*k) * f y * (ZMod.stdAddChar ((x-y)*k) * g (x-y))
  have hr : x*k = y*k + (x-y)*k := by ring
  rw [hr, AddChar.map_add_eq_mul]
  ring

theorem cyclicHat_pointwiseMul (f g : ZMod N → ℂ) :
    cyclicHat (fun x => f x * g x) = countingConv (cyclicHat f) (cyclicHat g) := by
  apply cyclicSynth_injective
  rw [cyclicSynth_hat]
  funext x
  rw [cyclicSynth_countingConv]
  rw [cyclicSynth_hat, cyclicSynth_hat]


/-- Real nonnegative frequency-by-frequency domination. -/
def cyclicDominates (u v : ZMod N → ℂ) : Prop :=
  ∀ k, ∃ a : ℝ, ‖cyclicHat u k‖ ≤ a ∧ cyclicHat v k = (a : ℂ)

theorem cyclicDominates_conv_corr (f : ZMod N → ℂ) :
    cyclicDominates (cyclicConv f f) (cyclicCorr f f) := by
  intro k
  refine ⟨‖cyclicHat f k‖ * ‖cyclicHat f k‖, ?_, ?_⟩
  · rw [cyclicHat_conv, norm_mul]
  · rw [cyclicHat_corr]
    exact (Complex.mul_conj _).trans (by rw [← Complex.sq_norm]; push_cast; ring)

theorem cyclicDominates_mul {u₁ u₂ v₁ v₂ : ZMod N → ℂ}
    (h₁ : cyclicDominates u₁ v₁) (h₂ : cyclicDominates u₂ v₂) :
    cyclicDominates (fun x => u₁ x * u₂ x) (fun x => v₁ x * v₂ x) := by
  intro k
  choose a ha hA using h₁
  choose b hb hB using h₂
  refine ⟨∑ j, a j * b (k-j), ?_, ?_⟩
  · rw [cyclicHat_pointwiseMul, countingConv]
    exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => by
      rw [norm_mul]
      exact mul_le_mul (ha j) (hb (k-j)) (norm_nonneg _) ((norm_nonneg _).trans (ha j)))
  · rw [cyclicHat_pointwiseMul, countingConv]
    push_cast
    exact sum_congr rfl fun j _ => by rw [hA, hB]

theorem cyclicDominates_cyclicConv {u₁ u₂ v₁ v₂ : ZMod N → ℂ}
    (h₁ : cyclicDominates u₁ v₁) (h₂ : cyclicDominates u₂ v₂) :
    cyclicDominates (cyclicConv u₁ u₂) (cyclicConv v₁ v₂) := by
  intro k
  obtain ⟨a, ha, hA⟩ := h₁ k
  obtain ⟨b, hb, hB⟩ := h₂ k
  refine ⟨a*b, ?_, ?_⟩
  · rw [cyclicHat_conv, norm_mul]
    exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)
  · rw [cyclicHat_conv, hA, hB]
    push_cast
    rfl

theorem cyclicDominates_eval_zero {u v : ZMod N → ℂ} (h : cyclicDominates u v) :
    ‖u 0‖ ≤ (v 0).re := by
  choose a ha hA using h
  rw [cyclic_inversion u 0, cyclic_inversion v 0]
  simp only [mul_zero, AddChar.map_zero_eq_one, one_mul]
  exact (norm_sum_le _ _).trans (by
    simp only [hA, ← Complex.ofReal_sum, Complex.ofReal_re]
    exact sum_le_sum (fun j _ => ha j))


theorem cyclicDominates_eval {u v : ZMod N → ℂ} (h : cyclicDominates u v) (x : ZMod N) :
    ‖u x‖ ≤ (v 0).re := by
  choose a ha hA using h
  rw [cyclic_inversion u x, cyclic_inversion v 0]
  simp only [mul_zero, AddChar.map_zero_eq_one, one_mul, hA, ← Complex.ofReal_sum,
    Complex.ofReal_re]
  exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => by
    simpa only [norm_mul, AddChar.norm_apply, one_mul] using ha j)

theorem cyclicDominates_posPower {u v : ZMod N → ℂ}
    (h : cyclicDominates u v) (p : ℕ) :
    cyclicDominates (fun x => u x ^ (p+1)) (fun x => v x ^ (p+1)) := by
  induction p with
  | zero => simpa only [Nat.zero_add, pow_one] using h
  | succ p ih => simpa only [Nat.succ_eq_add_one, pow_succ] using cyclicDominates_mul ih h

theorem cyclicDominates_selfCorr (f : ZMod N → ℂ) :
    cyclicDominates (cyclicCorr f f) (cyclicCorr f f) := by
  intro k
  obtain ⟨a, ha, he⟩ := cyclicHat_selfCorr f k
  refine ⟨a, ?_, he⟩
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]

/-- Comparison of every positive moment of a convolution with the self-correlation
moment against an autocorrelation measure. The comparison is uniform in the shift x. -/
theorem cyclic_moment_domination (f w : ZMod N → ℂ) (p : ℕ) (x : ZMod N) :
    ‖cyclicConv (fun y => cyclicConv f f y ^ (p+1)) (cyclicCorr w w) x‖ ≤
      (cyclicConv (fun y => cyclicCorr f f y ^ (p+1)) (cyclicCorr w w) 0).re :=
  cyclicDominates_eval
    (cyclicDominates_cyclicConv
      (cyclicDominates_posPower (cyclicDominates_conv_corr f) p)
      (cyclicDominates_selfCorr w)) x


/-- Parseval for normalized Haar measure on the source, counting measure
on frequencies. Written with normSq to avoid square roots. -/
theorem cyclic_parseval (f : ZMod N → ℂ) :
    (N : ℝ)⁻¹ * (∑ x, Complex.normSq (f x)) =
      ∑ k, Complex.normSq (cyclicHat f k) := by
  have hc (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := Complex.mul_conj z
  have he := cyclic_inversion (cyclicCorr f f) 0
  simp only [mul_zero, AddChar.map_zero_eq_one, one_mul, cyclicHat_corr, hc] at he
  rw [← Complex.ofReal_sum] at he
  rw [cyclicCorr, cyclicConv, countingConv] at he
  simp only [zero_sub, neg_neg, hc, ← Complex.ofReal_sum] at he
  have hh := congrArg Complex.re he
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.ofReal_re] at hh
  exact hh

theorem cyclic_parseval_conv (f g : ZMod N → ℂ) :
    (N : ℝ)⁻¹ * (∑ x, Complex.normSq (cyclicConv f g x)) =
      ∑ k, Complex.normSq (cyclicHat f k) * Complex.normSq (cyclicHat g k) := by
  rw [cyclic_parseval]
  simp only [cyclicHat_conv, Complex.normSq_mul]


theorem cyclicHat_injective : Function.Injective (cyclicHat (N := N)) := by
  intro f g h
  rw [← cyclicSynth_hat f, ← cyclicSynth_hat g, h]

theorem cyclicConv_assoc (f g h : ZMod N → ℂ) :
    cyclicConv (cyclicConv f g) h = cyclicConv f (cyclicConv g h) := by
  apply cyclicHat_injective
  funext k
  simp only [cyclicHat_conv, mul_assoc]

theorem cyclicConv_comm (f g : ZMod N → ℂ) : cyclicConv f g = cyclicConv g f := by
  apply cyclicHat_injective
  funext k
  simp only [cyclicHat_conv, mul_comm]

theorem cyclicHat_zero (f : ZMod N → ℂ) : cyclicHat f 0 = (N : ℂ)⁻¹ * ∑ x, f x := by
  rw [cyclicHat, ZMod.dft_apply_zero]


theorem cyclicConv_smul_left (f g : ZMod N → ℂ) (a : ℂ) :
    cyclicConv (a • f) g = a • cyclicConv f g := by
  funext x
  simp only [cyclicConv, countingConv, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
  ring

theorem cyclicConv_smul_right (f g : ZMod N → ℂ) (a : ℂ) :
    cyclicConv f (a • g) = a • cyclicConv f g := by
  rw [cyclicConv_comm, cyclicConv_smul_left, cyclicConv_comm g f]

theorem cyclicConv_scaled_sqrt (f : ZMod N → ℂ) {a : ℝ} (ha : 0 ≤ a) :
    cyclicConv ((Real.sqrt a : ℂ) • f) ((Real.sqrt a : ℂ) • f) =
      (a : ℂ) • cyclicConv f f := by
  rw [cyclicConv_smul_left, cyclicConv_smul_right, smul_smul, ← Complex.ofReal_mul,
    ← pow_two, Real.sq_sqrt ha]

theorem cyclicCorr_scaled_sqrt (f : ZMod N → ℂ) {a : ℝ} (ha : 0 ≤ a) :
    cyclicCorr ((Real.sqrt a : ℂ) • f) ((Real.sqrt a : ℂ) • f) =
      (a : ℂ) • cyclicCorr f f := by
  have hh : (fun x => star (((Real.sqrt a : ℂ) • f) (-x))) =
      (Real.sqrt a : ℂ) • fun x => star (f (-x)) := by
    funext x
    simp [Pi.smul_apply, smul_eq_mul, star_mul']
  rw [cyclicCorr, hh, cyclicConv_smul_left, cyclicConv_smul_right, smul_smul,
    ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt ha, cyclicCorr]

theorem cyclicConv_real (f g : ZMod N → ℂ)
    (hf : ∀ x, (f x).im = 0) (hg : ∀ x, (g x).im = 0) (x : ZMod N) :
    (cyclicConv f g x).im = 0 := by
  simp only [cyclicConv, countingConv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, add_zero,
    Complex.im_sum, hf, hg, sum_const_zero]

end Erdos160

#print axioms Erdos160.cyclicHat_conv
#print axioms Erdos160.cyclic_inversion
#print axioms Erdos160.cyclicHat_selfCorr
#print axioms Erdos160.cyclicHat_pointwiseMul
#print axioms Erdos160.cyclicDominates_conv_corr
#print axioms Erdos160.cyclicDominates_eval_zero
#print axioms Erdos160.cyclic_moment_domination
#print axioms Erdos160.cyclic_parseval_conv
#print axioms Erdos160.cyclicCorr_scaled_sqrt
