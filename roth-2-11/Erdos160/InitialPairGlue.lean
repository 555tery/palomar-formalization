module

public import Erdos160.InitialGeometry
public import Erdos160.InitialMomentLower
public import Erdos160.InitialMomentBridge

/-!
# The prepared initial step produces its pair

This module links the genuine 3-AP-free subset, small Bohr support,
normalized Fourier comparison, moment bootstrap, and sifting.
-/

@[expose] public section

namespace E160.Audit

open Finset Erdos160 Real
open scoped BigOperators

noncomputable section

variable {n : ℕ} [NeZero n] {A : Finset (ZMod n)} {x : Region n}

theorem initial_pair_prepared (P : InitialPrepared x A) (hA : A.Nonempty)
    (hodd : Odd n) {L : ℕ} (hL : 5 ≤ L) (hloss : log (2 / density A x.B) ≤ L)
    {H : Finset (ZMod n)} (hH : H.Nonempty) {u : ℝ} (hu : 0 ≤ u)
    (hu' : u ≤ initialScale x.d * P.s)
    (hHS : H ⊆ doubled (cyclicBohr x.Λ u)) :
    let a := density P.A' (cyclicBohr x.Λ P.r)
    ∃ U V, Sifting.LargePair a (32*L) H H U V ∧
      21/20 * ((U.card : ℝ) * V.card) ≤
        ∑ y ∈ U, ∑ z ∈ V, Sifting.phi P.A' a y z := by
  let δ := initialScale x.d
  have hd : 1 ≤ x.d := one_le_bohrRank _
  have hs := P.regular₂.1
  have hr := P.regular₁.1
  have hδ := initialScale_pos hd
  have hδ2 : 2*δ ≤ 1 := by
    have hh := initialScale_mul hd
    have hd' := mul_le_mul_of_nonneg_right hd hδ.le
    change x.d * δ = _ at hh
    change 1 * δ ≤ x.d * δ at hd'
    linarith
  have huS : 2*u ≤ P.s := by
    have hmul := mul_le_mul_of_nonneg_right hδ2 hs.le
    nlinarith only [hmul, hu']
  have hHsmall : H ⊆ cyclicBohr x.Λ P.s := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (hHS hz)
    exact cyclicBohr_mono _ (by linarith : u+u≤P.s) (cyclicBohr_add hy hy)
  have hcB : ((cyclicBohr x.Λ (P.r+2*P.s)).card : ℝ) ≤
      (1+1/10000000) * (cyclicBohr x.Λ P.r).card := by
    have huB : 0 ≤ 2*P.s/P.r := by positivity
    have hBound : 2*P.s/P.r ≤ 10*initialScale x.d := by
      apply (div_le_iff₀ hr).2
      nlinarith [mul_nonneg hδ.le hr.le, P.upper₂]
    have he : (1+2*P.s/P.r)*P.r = P.r+2*P.s := by
      rw [add_mul, one_mul, div_mul_cancel₀ _ hr.ne']
    simpa only [he] using initial_regular_count P.regular₁ huB hBound
  have hcE : ((cyclicBohr x.Λ (P.s+2*u)).card : ℝ) ≤
      (1+1/10000000) * (cyclicBohr x.Λ P.s).card := by
    have huE : 0 ≤ 2*u/P.s := by positivity
    have hBound : 2*u/P.s ≤ 10*initialScale x.d := by
      apply (div_le_iff₀ hs).2
      nlinarith [mul_nonneg hδ.le hs.le, hu']
    have he : (1+2*u/P.s)*P.s = P.s+2*u := by
      rw [add_mul, one_mul, div_mul_cancel₀ _ hs.ne']
    simpa only [he] using initial_regular_count P.regular₂ huE hBound
  have hnR : (0:ℝ) ≤ (cyclicBohr x.Λ P.r).card := Nat.cast_nonneg _
  have hnS : (0:ℝ) ≤ (cyclicBohr x.Λ P.s).card := Nat.cast_nonneg _
  apply initial_bohr_pair P.nonempty P.subset hH hHsmall hs.le le_rfl (by nlinarith only [hcB,hnR]) hL
  let B₁ := cyclicBohr x.Λ P.r
  let B₂ := cyclicBohr x.Λ P.s
  let E := doubled B₂
  let EPlus := doubled (cyclicBohr x.Λ (P.s+2*u))
  let C := doubled (P.A' ∩ B₂)
  let f := cyclicMu P.A' - cyclicMu (cyclicBohr x.Λ (P.r+2*P.s))
  have hf (z) : (f z).im = 0 := by simp [f, Pi.sub_apply, Complex.sub_im, cyclicMu_im]
  have hα := x.density_pos hA
  have hlog := exp_le_exp.mpr hloss
  rw [exp_log (by positivity : 0 < 2/density A x.B)] at hlog
  have hα' : 2 * exp (-(L:ℝ)) ≤ density A x.B := by
    rw [exp_neg]
    apply (mul_inv_le_iff₀ (exp_pos _)).mpr
    exact (div_le_iff₀ hα).mp hlog |>.trans_eq (mul_comm _ _)
  have hMass : exp (-(L:ℝ))/2 ≤ (C.card : ℝ)/E.card := by
    rw [show (C.card:ℝ)/E.card = density (P.A'∩B₂) B₂ from doubled_relative_density hodd _ _]
    have hh := mul_le_mul_of_nonneg_left hα' (show (0:ℝ) ≤ 9999/10000 by norm_num)
    linarith only [hh,P.mass₂,(exp_pos (-(L:ℝ))).le]
  have hOb (z) (hz : z ∈ C) : (1/2:ℝ) ≤ ‖((cyclicBeta B₁ : ℝ) : ℂ) * cyclicConv f f z‖ := by
    have hsi : P.A' ∩ cyclicBohr x.Λ P.r = P.A' := inter_eq_left.mpr P.subset
    have h := initial_bohr_obstruction P.free P.small₂ (show P.r+2*P.s≤P.r+2*P.s from le_rfl)
      (by simpa only [hsi] using P.size) (by nlinarith only [hcB,hnR]) hz
    simpa only [B₁,f,hsi] using h
  have hE := (cyclicBohr_nonempty x.Λ hs.le).image (fun y => y+y)
  have hEP := (cyclicBohr_nonempty x.Λ (by positivity : 0 ≤ P.s+2*u)).image (fun y => y+y)
  exact initial_even_corr_moment (cyclicBeta_pos (cyclicBohr_nonempty x.Λ hr.le)).le
    hE hEP hH f hf L (by omega)
    (fun z hz => doubled_cyclicBohr_neg (doubled_mono inter_subset_right hz))
    hMass hOb (doubled_bohr_mu_envelope hodd hH hHS hs.le (by positivity) le_rfl
      (by nlinarith only [hcE,hnS]))

end
end E160.Audit

#print axioms E160.Audit.initial_pair_prepared
