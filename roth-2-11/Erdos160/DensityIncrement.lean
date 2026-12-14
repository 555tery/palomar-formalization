module
public import Erdos160.InitialDensity
public import Erdos160.SpectralIncrement

/-!
# From a cyclic convolution peak to a translated density increment

Here all measures are explicit indicators, all translated sets are actual
finite subsets of Z/NZ. We also obtain the initial smoothed envelope from
the small difference-set inclusion and an elementary cardinality ratio.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ZMod

namespace Erdos160

open Finset

variable {N : ℕ} [NeZero N] {A B U V : Finset (ZMod N)}
variable {Λ : Finset (Multiplicative (ZMod N) →* ℂ)} {r s t : ℝ}

theorem haar_cyclicMu (hA : A.Nonempty) : HaarProbability (cyclicMu A) := by
  refine ⟨?_, by rw [cyclicHat_zero]; exact cyclicMu_mean hA⟩
  intro x
  simp only [cyclicMu, Complex.ofReal_re, Complex.ofReal_im, and_true]
  unfold Sifting.mu
  split <;> positivity

theorem haar_cyclicMu_corr (hA : A.Nonempty) :
    HaarProbability (cyclicCorr (cyclicMu A) (cyclicMu A)) := by
  rw [cyclicCorr_mu]
  apply haar_conv (haar_cyclicMu hA)
  exact haar_cyclicMu (by rw [← card_pos, reflected_card]; exact card_pos.mpr hA)

omit [NeZero N] in
theorem reprCount_translatedPart (A V : Finset (ZMod N)) (x : ZMod N) :
    reprCount A V x = (translatedPart A (reflected V) x).card := by
  rw [reprCount_comm]
  refine card_bij (fun v _ => -v) ?_ ?_ ?_
  · intro v hv
    obtain ⟨hv₁, hv₂⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_reflected.mpr (by simpa using hv₁), by simpa [sub_eq_add_neg] using hv₂⟩
  · intro _ _ _ _ he
    exact neg_injective he
  · intro y hy
    obtain ⟨hy₁, hy₂⟩ := mem_filter.mp hy
    exact ⟨-y, mem_filter.mpr ⟨mem_reflected.mp hy₁, by simpa using hy₂⟩, neg_neg _⟩

/-- Without symmetry, convolution gives a translate of the *reflected* set. -/
theorem density_conv_reflected (hA : A.Nonempty) (V : Finset (ZMod N)) (x : ZMod N) :
    cyclicBeta A * (cyclicConv (cyclicMu A) (cyclicMu V) x).re =
      translatedDensity A (reflected V) x := by
  have pA : (A.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hA).ne'
  have he := congrArg Complex.re (cyclicBeta_conv A A V x)
  rw [Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_re, Complex.ofReal_re] at he
  rw [he, pairMass, reprCount_translatedPart, translatedDensity, reflected_card,
    mul_div_mul_left _ _ pA]

/-- Every cyclic Bohr set is symmetric. -/
theorem density_conv_bohr (hA : A.Nonempty) (Λ : Finset (Multiplicative (ZMod N) →* ℂ))
    (r : ℝ) (x : ZMod N) :
    cyclicBeta A * (cyclicConv (cyclicMu A) (cyclicMu (cyclicBohr Λ r)) x).re =
      translatedDensity A (cyclicBohr Λ r) x := by
  rw [density_conv_reflected hA, reflected_cyclicBohr]

/-- A peak on a new Bohr set gives an actual translated subset retaining
the 3-AP-free property. The old frequencies need not be contained in Λ. -/
theorem density_increment_of_peak (hA : A.Nonempty) (hB : B.Nonempty)
    (hf : ThreeAPFree (↑A : Set (ZMod N))) {M : ℝ} {x : ZMod N}
    (hpeak : M ≤ cyclicBeta B *
      (cyclicConv (cyclicMu A) (cyclicMu (cyclicBohr Λ r)) x).re) :
    ∃ C ⊆ cyclicBohr Λ r, ThreeAPFree (↑C : Set (ZMod N)) ∧
        M * ((A.card : ℝ) / B.card) ≤ (C.card : ℝ) / (cyclicBohr Λ r).card := by
  refine ⟨translatedPart A (cyclicBohr Λ r) x, translatedPart_subset ..,
    translatedPart_free hf _ _, ?_⟩
  change _ ≤ translatedDensity _ _ _
  rw [← density_conv_bohr hA]
  have pB : (B.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hB).ne'
  have hβ : cyclicBeta B * ((A.card : ℝ) / B.card) = cyclicBeta A := by
    unfold cyclicBeta
    field_simp
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hpeak (by positivity : 0 ≤ (A.card : ℝ) / B.card)
    _ = _ := by rw [mul_right_comm, hβ]

theorem density_increment_smoothed (hA : A.Nonempty) (hB : B.Nonempty)
    (hf : ThreeAPFree (↑A : Set (ZMod N))) {w : ZMod N → ℂ} (hw : HaarProbability w)
    {M : ℝ} (hsm : M ≤ cyclicBeta B *
      (cyclicConv w (cyclicConv (cyclicMu A) (cyclicMu (cyclicBohr Λ r))) 0).re) :
    ∃ C ⊆ cyclicBohr Λ r, ThreeAPFree (↑C : Set (ZMod N)) ∧
        M * ((A.card : ℝ) / B.card) ≤ (C.card : ℝ) / (cyclicBohr Λ r).card := by
  obtain ⟨x, hx⟩ := exists_re_peak_of_smoothed hw
    (le_refl (cyclicConv w (cyclicConv (cyclicMu A) (cyclicMu (cyclicBohr Λ r))) 0).re)
  exact density_increment_of_peak hA hB hf
    (hsm.trans (mul_le_mul_of_nonneg_left hx (cyclicBeta_pos hB).le))

theorem density_increment_high_mass (hA : A.Nonempty) (hB : B.Nonempty)
    (hf : ThreeAPFree (↑A : Set (ZMod N))) (hr : 0 ≤ r)
    (S : Finset (ZMod N)) {threshold mass : ℝ} (ht : 0 ≤ threshold)
    (hS : ∀ k ∈ S, threshold ≤ Complex.normSq (cyclicHat (cyclicMu (cyclicBohr Λ r)) k))
    (hmass : mass ≤ cyclicBeta B * ∑ k ∈ S, Complex.normSq (cyclicHat (cyclicMu A) k)) :
    ∃ C ⊆ cyclicBohr Λ r, ThreeAPFree (↑C : Set (ZMod N)) ∧
        (threshold * mass) * ((A.card : ℝ) / B.card) ≤ (C.card : ℝ) / (cyclicBohr Λ r).card := by
  obtain ⟨x, hx⟩ := high_mass_increment (cyclicMu A) (cyclicMu (cyclicBohr Λ r)) S
    (haar_cyclicMu hA) (haar_cyclicMu (cyclicBohr_nonempty Λ hr)) ht hS (le_refl _)
  apply density_increment_of_peak hA hB hf (x := x)
  refine (mul_le_mul_of_nonneg_left hmass ht).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hx (cyclicBeta_pos hB).le


theorem constant_conv_on_support {w f : ZMod N → ℂ} (hw : HaarProbability w)
    {x : ZMod N} {c : ℂ} (h : ∀ y, w y ≠ 0 → f (x-y) = c) :
    cyclicConv f w x = c := by
  have hw' := hw.2
  rw [cyclicHat_zero] at hw'
  have he : countingConv f w x = ∑ y, c * w y := by
    refine Fintype.sum_equiv (Equiv.subLeft x) _ _ ?_
    intro z
    change f z * w (x-z) = c * w (x-z)
    by_cases hz : w (x-z) = 0
    · rw [hz, mul_zero, mul_zero]
    · have hf := h (x-z) hz
      rw [sub_sub_cancel] at hf
      rw [hf]
  rw [cyclicConv, he, ← mul_sum, mul_left_comm, hw', mul_one]

/-- Initial smoothed envelope. It is enough that all translates E − supp(w)
lie inside P and that P is at most twice as large as E. -/
theorem mu_envelope {E P : Finset (ZMod N)}
    (hE : E.Nonempty) (hP : P.Nonempty) (hreg : (P.card : ℝ) ≤ 2 * E.card)
    {w : ZMod N → ℂ} (hw : HaarProbability w)
    (hEP : ∀ x ∈ E, ∀ y, w y ≠ 0 → x-y ∈ P) (x : ZMod N) :
    (cyclicMu E x).re ≤ 2 * (cyclicConv (cyclicMu P) w x).re := by
  by_cases hx : x ∈ E
  · have hc : cyclicConv (cyclicMu P) w x = (N : ℂ) / P.card :=
      constant_conv_on_support hw fun y hy => by rw [cyclicMu_apply, if_pos (hEP x hx y hy)]
    have pE : (0 : ℝ) < E.card := by exact_mod_cast card_pos.mpr hE
    have pP : (0 : ℝ) < P.card := by exact_mod_cast card_pos.mpr hP
    rw [hc, cyclicMu_apply, if_pos hx]
    have h : (N : ℝ) / E.card ≤ 2 * ((N : ℝ) / P.card) := by
      rw [← mul_div_assoc, div_le_div_iff₀ pE pP]
      linarith only [mul_le_mul_of_nonneg_left hreg (Nat.cast_nonneg N)]
    simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re] using h
  · rw [cyclicMu_apply, if_neg hx, Complex.zero_re]
    exact mul_nonneg (by norm_num) ((haar_conv (haar_cyclicMu hP) hw).1 x).1

/-- §1 envelope for the difference distribution of two uniform H-points.
This is the input required by the Fourier moment comparison. -/
theorem bohr_mu_envelope {H : Finset (ZMod N)} (hH : H.Nonempty)
    (hHS : H ⊆ cyclicBohr Λ s) (hr : 0 ≤ r) (ht : 0 ≤ t) (hrt : r + 2*s ≤ t)
    (hreg : ((cyclicBohr Λ t).card : ℝ) ≤ 2 * (cyclicBohr Λ r).card) (x : ZMod N) :
    (cyclicMu (cyclicBohr Λ r) x).re ≤
      2 * (cyclicConv (cyclicMu (cyclicBohr Λ t)) (cyclicCorr (cyclicMu H) (cyclicMu H)) x).re := by
  apply mu_envelope (cyclicBohr_nonempty Λ hr) (cyclicBohr_nonempty Λ ht)
    hreg (haar_cyclicMu_corr hH) _ x
  intro z hz y hy
  exact cyclicBohr_mono Λ (by linarith : r + (s+s) ≤ t)
    (cyclicBohr_sub hz (cyclicCorr_bohr_support hHS hy))


theorem doubled_cyclicBohr_subset (Λ : Finset (Multiplicative (ZMod N) →* ℂ)) (s : ℝ) :
    doubled (cyclicBohr Λ s) ⊆ cyclicBohr Λ (2*s) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [two_mul]
  exact cyclicBohr_add hy hy

theorem doubled_cyclicBohr_neg {x : ZMod N} (hx : x ∈ doubled (cyclicBohr Λ s)) :
    -x ∈ doubled (cyclicBohr Λ s) := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨-y,cyclicBohr_neg hy,by abel⟩

theorem doubled_bohr_mu_envelope (hodd : Odd N) {H : Finset (ZMod N)} (hH : H.Nonempty)
    (hHS : H ⊆ doubled (cyclicBohr Λ s)) (hr : 0 ≤ r) (ht : 0 ≤ t) (hrt : r + 2*s ≤ t)
    (hreg : ((cyclicBohr Λ t).card : ℝ) ≤ 2 * (cyclicBohr Λ r).card) (x : ZMod N) :
    (cyclicMu (doubled (cyclicBohr Λ r)) x).re ≤
      2 * (cyclicConv (cyclicMu (doubled (cyclicBohr Λ t))) (cyclicCorr (cyclicMu H) (cyclicMu H)) x).re := by
  have hc : ((doubled (cyclicBohr Λ t)).card : ℝ) ≤ 2 * (doubled (cyclicBohr Λ r)).card := by
    rwa [doubled_card hodd,doubled_card hodd]
  apply mu_envelope ((cyclicBohr_nonempty Λ hr).image _) ((cyclicBohr_nonempty Λ ht).image _)
    hc (haar_cyclicMu_corr hH) _ x
  intro z hz y hy
  obtain ⟨u,hu,v,hv,rfl⟩ := cyclicCorr_mu_nonzero hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  obtain ⟨b,hb,rfl⟩ := mem_image.mp (hHS hu)
  obtain ⟨c,hc',rfl⟩ := mem_image.mp (hHS hv)
  refine mem_image.mpr ⟨a-(b-c), ?_, by abel⟩
  exact cyclicBohr_mono Λ (by linarith : r + (s+s) ≤ t) (cyclicBohr_sub ha (cyclicBohr_sub hb hc'))

theorem cyclicConv_mu_avg (H : Finset (ZMod N)) (g : ZMod N → ℂ) (x : ZMod N) :
    cyclicConv (cyclicMu H) g x = (∑ y ∈ H, g (x-y)) / H.card := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  simp only [cyclicConv, countingConv, cyclicMu_apply, ite_mul, zero_mul,
    Fintype.sum_ite_mem, ← mul_sum, ← mul_assoc, ← mul_div_assoc, inv_mul_cancel₀ hN]
  ring

theorem cyclicConv_corr_avg (H : Finset (ZMod N)) (g : ZMod N → ℂ) :
    cyclicConv g (cyclicCorr (cyclicMu H) (cyclicMu H)) 0 =
      (∑ u ∈ H, ∑ v ∈ H, g (u-v)) / (H.card : ℂ)^2 := by
  rw [cyclicCorr_mu, ← cyclicConv_assoc, cyclicConv_comm _ (cyclicMu (reflected H)),
    cyclicConv_mu_avg, reflected_card, reflected, sum_image neg_injective.injOn, cyclicConv_comm g]
  simp only [zero_sub, neg_neg, cyclicConv_mu_avg, ← Finset.sum_div]
  ring

theorem cyclicConv_corr_avg_re (H : Finset (ZMod N)) (g : ZMod N → ℂ) :
    (cyclicConv g (cyclicCorr (cyclicMu H) (cyclicMu H)) 0).re =
      (∑ u ∈ H, ∑ v ∈ H, (g (u-v)).re) / (H.card : ℝ)^2 := by
  simp only [cyclicConv_corr_avg, div_eq_mul_inv, ← Complex.ofReal_natCast,
    ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.re_sum]

end Erdos160

#print axioms Erdos160.haar_cyclicMu
#print axioms Erdos160.density_conv_bohr
#print axioms Erdos160.density_increment_smoothed
#print axioms Erdos160.density_increment_high_mass
#print axioms Erdos160.bohr_mu_envelope
#print axioms Erdos160.doubled_bohr_mu_envelope
#print axioms Erdos160.cyclicConv_corr_avg_re

