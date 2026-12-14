module

public import Erdos160.SpectralIncrement
public import Erdos160.DensityIncrement
public import Erdos160.MomentBootstrap

/-!
# Large initial moment for the actual balanced correlation

Combines the density of the obstruction subset and its localized envelope
with the normalized Fourier moment comparison. Geometry and parameters for
constructing those sets are supplied by the initial-stage proof.
-/

@[expose] public section

namespace Erdos160

open Finset
open scoped BigOperators

noncomputable section

variable {N : ℕ} [NeZero N]

theorem cyclicMu_im (H : Finset (ZMod N)) (x : ZMod N) : (cyclicMu H x).im = 0 := by
  simp [cyclicMu]

theorem cyclic_conv_at_zero_reindex (E : Finset (ZMod N)) (F : ZMod N → ℂ) :
    (cyclicConv (cyclicMu E) F 0).re =
      ∑ x, ((N : ℝ)⁻¹ * (cyclicMu E (-x)).re) * (F x).re := by
  rw [cyclicConv_comm]
  simp only [cyclicConv, countingConv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum,
    zero_sub, cyclicMu_im, mul_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem cyclic_subset_weight {C E : Finset (ZMod N)} (hE : E.Nonempty)
    (hC : ∀ x ∈ C, -x ∈ E) :
    ∑ x ∈ C, ((N : ℝ)⁻¹ * (cyclicMu E (-x)).re) = (C.card : ℝ)/E.card := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hc : (E.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hE).ne'
  calc
    _ = ∑ _x ∈ C, (E.card : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [cyclicMu_apply, if_pos (hC _ hi)]
      simp only [← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
      field_simp
    _ = _ := by simp [div_eq_mul_inv, nsmul_eq_mul]

theorem initial_even_corr_moment {E EPlus H C : Finset (ZMod N)} {β : ℝ} (hβ : 0 ≤ β)
    (hE : E.Nonempty) (hPlus : EPlus.Nonempty) (hH : H.Nonempty)
    (f : ZMod N → ℂ) (hf : ∀ x, (f x).im = 0)
    (L : ℕ) (hL : 4 ≤ L)
    (hC : ∀ x ∈ C, -x ∈ E)
    (hMass : Real.exp (-(L:ℝ))/2 ≤ (C.card : ℝ)/E.card)
    (hObstruct : ∀ x ∈ C, (1/2:ℝ) ≤ ‖(β : ℂ) * cyclicConv f f x‖)
    (henv : ∀ x, (cyclicMu E x).re ≤ 2 *
      (cyclicConv (cyclicMu EPlus) (cyclicCorr (cyclicMu H) (cyclicMu H)) x).re) :
    (1/4:ℝ)^(2*L) ≤
      β^(2*L) * (cyclicConv (fun x => (cyclicCorr f f x)^(2*L))
        (cyclicCorr (cyclicMu H) (cyclicMu H)) 0).re := by
  let f' : ZMod N → ℂ := (Real.sqrt β : ℂ) • f
  let g : ZMod N → ℝ := fun x => (cyclicConv f' f' x).re
  let w : ZMod N → ℝ := fun x => (N : ℝ)⁻¹ * (cyclicMu E (-x)).re
  have hf' (x) : (f' x).im = 0 := by simp [f', Pi.smul_apply, Complex.mul_im, hf]
  have hg (x) : ((g x : ℝ) : ℂ) = cyclicConv f' f' x := by
    apply Complex.ext
    · simp [g]
    · simp [cyclicConv_real f' f' hf' hf' x]
  have hp (x) : (cyclicConv f' f' x ^ (2*L)).re = g x ^ (2*L) := by
    rw [← hg, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hw (x : ZMod N) (_ : x ∈ (univ : Finset (ZMod N))) : 0 ≤ w x :=
    mul_nonneg (by positivity) ((haar_cyclicMu hE).1 (-x)).1
  have hcg (x : ZMod N) (hx : x ∈ C) : (1/2:ℝ) ≤ |g x| := by
    have hh := hObstruct x hx
    rw [← smul_eq_mul, ← Pi.smul_apply, ← cyclicConv_scaled_sqrt f hβ] at hh
    change (1/2:ℝ) ≤ ‖cyclicConv f' f' x‖ at hh
    rw [← hg x, Complex.norm_real, Real.norm_eq_abs] at hh
    exact hh
  have hlow := initial_even_moment_on_set (s := univ) (subset_univ C) w g L hL hw hcg
    (by simpa only [w, cyclic_subset_weight hE hC] using hMass)
  let ν := cyclicCorr (cyclicMu H) (cyclicMu H)
  have heven : Even (2*L) := ⟨L, by omega⟩
  let p := 2*L-1
  have hp' : p+1 = 2*L := by dsimp [p]; omega
  have hUpper := covered_moment (f := f') (w := cyclicMu H) (e := cyclicMu E)
    (ePlus := cyclicMu EPlus) p 2 (by norm_num) (haar_cyclicMu hH) (haar_cyclicMu hE)
    (haar_cyclicMu hPlus)
    (fun x => by rw [hp', hp]; exact heven.pow_nonneg _) henv
  simp only [hp', cyclic_conv_at_zero_reindex E, hp] at hUpper
  have hh : (1/4:ℝ)^(2*L) ≤ (cyclicConv (fun x => cyclicCorr f' f' x ^ (2*L)) ν 0).re :=
    hlow.trans (by dsimp only [ν]; dsimp only [w] at hlow; linarith only [hUpper])
  have heq : (fun x => cyclicCorr f' f' x ^ (2*L)) =
      (β : ℂ) ^ (2*L) • (fun x => (cyclicCorr f f x)^(2*L)) := by
    funext x
    rw [show cyclicCorr f' f' = (β : ℂ) • cyclicCorr f f from cyclicCorr_scaled_sqrt f hβ]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [heq, cyclicConv_smul_left] at hh
  simpa only [Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_pow, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ν] using hh

end
end Erdos160

#print axioms Erdos160.initial_even_corr_moment
