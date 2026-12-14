module

public import Erdos160.DensityIncrement
public import Erdos160.MomentBootstrap

/-!
# From a normalized Fourier moment to the first actual large pair

The smoothing kernel is precisely the autocorrelation of the Haar-normalized
indicator of H. Its action is the uniform average over H×H, even for
nonsymmetric H. The zero-th moment is treated separately. Positive moments
are nonnegative by Fourier domination. The sift used here is the mean
version, which for p ≥ 10 already yields mean at least 1.05.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ZMod
open Finset

namespace Erdos160

variable {N : ℕ} [NeZero N]

theorem cyclicConv_corr_pair (g : ZMod N → ℂ) (H : Finset (ZMod N)) (x : ZMod N) :
    cyclicConv g (cyclicCorr (cyclicMu H) (cyclicMu H)) x =
      ((H.card:ℂ)*H.card)⁻¹ * ∑ u ∈ H, ∑ v ∈ H, g (x+(u-v)) := by
  rw [cyclicCorr_mu, ← cyclicConv_assoc, cyclicConv_comm _ (cyclicMu (reflected H)),
    cyclicConv_comm g, cyclicConv_mu_avg, reflected_card, reflected,
    sum_image (neg_injective.injOn)]
  simp_rw [cyclicConv_mu_avg, sub_neg_eq_add, add_sub_assoc, ← Finset.sum_div]
  ring

def balCorr (B A P : Finset (ZMod N)) (x : ZMod N) : ℝ :=
  ((cyclicBeta B : ℂ) * cyclicCorr (cyclicMu A - cyclicMu P) (cyclicMu A - cyclicMu P) x).re

theorem balCorr_cast (B A P : Finset (ZMod N)) (x : ZMod N) :
    (balCorr B A P x : ℂ) =
      (cyclicBeta B : ℂ) * cyclicCorr (cyclicMu A - cyclicMu P) (cyclicMu A - cyclicMu P) x := by
  rw [balCorr, balanced_corr_identity, Complex.ofReal_re]

/-- Equality of moments, for any degree, on the finite real and cyclic complex sides. -/
theorem balanced_pair_moment (B A P H : Finset (ZMod N)) (p : ℕ) :
    let f := cyclicMu A - cyclicMu P
    (∑ z ∈ H ×ˢ H, ((H.card:ℝ)*H.card)⁻¹ * balCorr B A P (z.1-z.2)^p) =
      (cyclicBeta B)^p * (cyclicConv (fun y => (cyclicCorr f f y)^p)
        (cyclicCorr (cyclicMu H) (cyclicMu H)) 0).re := by
  let f := cyclicMu A - cyclicMu P
  have h (x : ZMod N) :
      balCorr B A P x ^ p = (cyclicBeta B) ^ p * (cyclicCorr f f x ^ p).re := by
    have hc := congrArg Complex.re (congrArg (fun z : ℂ => z ^ p) (balCorr_cast B A P x))
    rw [← Complex.ofReal_pow, Complex.ofReal_re, mul_pow, ← Complex.ofReal_pow,
      Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_re] at hc
    exact hc
  dsimp only
  rw [cyclicConv_corr_pair, sum_product]
  simp only [zero_add, h, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_inv,
    Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_re, Complex.re_sum, ← mul_sum]
  unfold f
  ring

theorem balanced_pair_moment_nonneg (B A P H : Finset (ZMod N)) (j : ℕ) :
    0 ≤ ∑ z ∈ H ×ˢ H, ((H.card:ℝ)*H.card)⁻¹ * balCorr B A P (z.1-z.2)^j := by
  cases j with
  | zero =>
    simp only [pow_zero]
    positivity
  | succ k =>
    rw [balanced_pair_moment]
    apply mul_nonneg (pow_nonneg (by unfold cyclicBeta; positivity) _)
    exact (norm_nonneg _).trans
      (cyclic_moment_domination (cyclicMu A - cyclicMu P) (cyclicMu H) k 0)

variable {A B P H : Finset (ZMod N)} {p : ℕ}

/-- The moment required by sift_mean, supplied directly by the lower bound on
the Fourier convolution and the pointwise correlation approximation. -/
theorem first_sift_input (hA : A.Nonempty) (hB : B.Nonempty)
    (hH : H.Nonempty) (hp : 2 ≤ p)
    (happrox : ∀ u ∈ H, ∀ v ∈ H,
      |Sifting.phi A ((A.card:ℝ) / B.card) u v -
        (1 + balCorr B A P (u-v))| ≤ 1/1000)
    (hbig : let f := cyclicMu A - cyclicMu P
      (1/4:ℝ)^p ≤ (cyclicBeta B)^p * (cyclicConv (fun y => (cyclicCorr f f y)^p)
        (cyclicCorr (cyclicMu H) (cyclicMu H)) 0).re) :
    (H.card : ℝ) * H.card * (27/25:ℝ)^(16*p) ≤
      ∑ u ∈ H, ∑ v ∈ H, (Sifting.phi A ((A.card:ℝ) / B.card) u v)^(16*p) := by
  let a := (A.card:ℝ) / B.card
  have ha : 0 < a := div_pos (by exact_mod_cast card_pos.mpr hA)
    (by exact_mod_cast card_pos.mpr hB)
  have hc : 0 < (H.card:ℝ) := by exact_mod_cast card_pos.mpr hH
  let w := fun _ : ZMod N × ZMod N => ((H.card:ℝ)*H.card)⁻¹
  let f := fun z : ZMod N × ZMod N => balCorr B A P (z.1-z.2)
  let g := fun z : ZMod N × ZMod N => Sifting.phi A a z.1 z.2
  have hsize : ∑ z ∈ H ×ˢ H, w z = 1 := by
    rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul]
    exact mul_inv_cancel₀ (mul_pos hc hc).ne'
  have hg (z : ZMod N × ZMod N) (_ : z ∈ H ×ˢ H) : 0 ≤ g z :=
    Sifting.phi_nonneg A ha _ _
  have hfg (z : ZMod N × ZMod N) (hz : z ∈ H ×ˢ H) : |g z - (f z + 1)| ≤ 1/1000 := by
    rw [add_comm]
    exact happrox _ (mem_product.mp hz).1 _ (mem_product.mp hz).2
  have hbig' : (1/4:ℝ)^p ≤ ∑ z ∈ H ×ˢ H, w z * f z ^ p :=
    hbig.trans_eq (balanced_pair_moment B A P H p).symm
  have hh := approximate_initial_moment w f g p hp (fun _ _ => by unfold w; positivity)
    hsize hg hfg (fun j _ => balanced_pair_moment_nonneg B A P H j) hbig'
  simp only [w, g, ← mul_sum, sum_product] at hh
  exact (le_inv_mul_iff₀ (mul_pos hc hc)).mp hh

/-- Bounds for the nonempty initial pair. In particular no extraction of
a real q-th root and no regularity assumption on H itself are needed. -/
theorem initial_pair_of_moment (hA : A.Nonempty) (hB : B.Nonempty)
    (hH : H.Nonempty) (hp : 10 ≤ p)
    (happrox : ∀ u ∈ H, ∀ v ∈ H,
      |Sifting.phi A ((A.card:ℝ) / B.card) u v -
        (1 + balCorr B A P (u-v))| ≤ 1/1000)
    (hbig : let f := cyclicMu A - cyclicMu P
      (1/4:ℝ)^p ≤ (cyclicBeta B)^p * (cyclicConv (fun y => (cyclicCorr f f y)^p)
        (cyclicCorr (cyclicMu H) (cyclicMu H)) 0).re) :
    let a := (A.card:ℝ) / B.card
    ∃ U V, Sifting.LargePair a (16*p) H H U V ∧
      21/20 * ((U.card : ℝ) * V.card) ≤
        ∑ x ∈ U, ∑ y ∈ V, Sifting.phi A a x y := by
  let a := (A.card:ℝ) / B.card
  have ha : 0 < a := div_pos (by exact_mod_cast card_pos.mpr hA)
    (by exact_mod_cast card_pos.mpr hB)
  have he := first_sift_input hA hB hH (by omega : 2 ≤ p) happrox hbig
  obtain ⟨U, V, hUV, hmean⟩ :=
    Sifting.sift_mean hA hH hH ha (M := 27/25) (by norm_num) (by omega : 0 < 16*p) he
  have ht : (160:ℝ) ≤ ↑(16*p) := by exact_mod_cast (show 160 ≤ 16*p by omega)
  have hdiv : 4 / (↑(16*p):ℝ) ≤ 1/40 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  refine ⟨U, V, hUV, le_trans ?_ hmean⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [hdiv]

/-- Initial Bohr correlation and the even moment at p=2L give the pair. -/
theorem initial_bohr_pair {Λ : Finset (Multiplicative (ZMod N) →* ℂ)} {r s t : ℝ}
    (hA : A.Nonempty) (hAB : A ⊆ cyclicBohr Λ r) (hH : H.Nonempty)
    (hHS : H ⊆ cyclicBohr Λ s) (hs : 0 ≤ s) (hrt : r + 2*s ≤ t)
    (hreg : 999 * ((cyclicBohr Λ t).card : ℝ) ≤ 1000 * (cyclicBohr Λ r).card)
    {L : ℕ} (hL : 5 ≤ L)
    (hbig : let f := cyclicMu A - cyclicMu (cyclicBohr Λ t)
      (1/4:ℝ)^(2*L) ≤ (cyclicBeta (cyclicBohr Λ r))^(2*L) *
        (cyclicConv (fun y => (cyclicCorr f f y)^(2*L))
          (cyclicCorr (cyclicMu H) (cyclicMu H)) 0).re) :
    let a := (A.card:ℝ) / (cyclicBohr Λ r).card
    ∃ U V, Sifting.LargePair a (32*L) H H U V ∧
      21/20 * ((U.card : ℝ) * V.card) ≤
        ∑ x ∈ U, ∑ y ∈ V, Sifting.phi A a x y := by
  rw [show 32*L = 16*(2*L) by omega]
  exact initial_pair_of_moment (P := cyclicBohr Λ t) hA (hA.mono hAB) hH
    (by omega : 10 ≤ 2*L) (fun _ hu _ hv =>
      initial_bohr_correlation hA hAB hHS hs hrt hreg hu hv) hbig

end Erdos160

#print axioms Erdos160.cyclicConv_corr_pair
#print axioms Erdos160.balanced_pair_moment
#print axioms Erdos160.balanced_pair_moment_nonneg
#print axioms Erdos160.initial_pair_of_moment
#print axioms Erdos160.initial_bohr_pair
