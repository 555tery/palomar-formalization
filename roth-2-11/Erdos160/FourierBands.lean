module

public import Erdos160.DensityIncrement

/-!
# Mixed Fourier bands and density peaks

The input statistics are the actual two self means, a lower bound for
each tenfold shift, and character control on a new averaging set.
No upper bound on the Fourier tail is assumed. The direct and sparse
branches and the high mass alternative use the same normalized transforms.
-/

@[expose] public section

noncomputable section

open Finset
open scoped BigOperators ZMod ComplexConjugate Classical

namespace Erdos160.Bands

variable {N : ℕ} [NeZero N]
variable {A B U V X W : Finset (ZMod N)}
variable {a b β T : ℝ} {f g u v w z φ : ZMod N → ℂ}


/-- Multiplication of an autocorrelation by the reference density β. -/
def base (β : ℝ) (f : ZMod N → ℂ) (x : ZMod N) : ℂ :=
  (β : ℂ) * cyclicCorr f f x

def mixed (β : ℝ) (f u v : ZMod N → ℂ) : ZMod N → ℂ :=
  cyclicConv (cyclicCorr u v) (base β f)

/-- Convolve m times by the distribution of a difference of two X-points. -/
def smooth (z φ : ZMod N → ℂ) : ℕ → (ZMod N → ℂ)
  | 0 => φ
  | m + 1 => cyclicConv (cyclicCorr z z) (smooth z φ m)

def band (z : ZMod N → ℂ) (θ : ℝ) : Finset (ZMod N) :=
  univ.filter (fun k => θ ≤ ‖cyclicHat z k‖)

@[simp] theorem mem_band {k : ZMod N} : k ∈ band z a ↔ a ≤ ‖cyclicHat z k‖ :=
  by simp [band]

def weight (β : ℝ) (f : ZMod N → ℂ) (k : ZMod N) : ℝ :=
  β * Complex.normSq (cyclicHat f k)

def energy (β : ℝ) (f z : ZMod N → ℂ) : ℝ :=
  ∑ k ∈ band z (1/2), weight β f k

theorem weight_nonneg (hβ : 0 ≤ β) (f : ZMod N → ℂ) (k : ZMod N) :
    0 ≤ weight β f k := mul_nonneg hβ (Complex.normSq_nonneg _)

theorem hat_scaled (c : ℂ) (g : ZMod N → ℂ) (k : ZMod N) :
    cyclicHat (fun x => c * g x) k = c * cyclicHat g k := by
  change cyclicHat (c • g) k = _
  rw [cyclicHat, cyclicHat, map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]

theorem hat_base (β : ℝ) (f : ZMod N → ℂ) (k : ZMod N) :
    cyclicHat (base β f) k = (weight β f k : ℂ) := by
  unfold base weight
  rw [hat_scaled, cyclicHat_corr, Complex.ofReal_mul]
  exact congrArg (fun r : ℂ => (β : ℂ) * r) (Complex.mul_conj _)

theorem hat_mixed (β : ℝ) (f u v : ZMod N → ℂ) (k : ZMod N) :
    cyclicHat (mixed β f u v) k =
      (weight β f k : ℂ) * cyclicHat u k * star (cyclicHat v k) := by
  rw [mixed, cyclicHat_conv, hat_base, cyclicHat_corr]
  ring

theorem norm_mixed (hβ : 0 ≤ β) (f u v : ZMod N → ℂ) (k : ZMod N) :
    ‖cyclicHat (mixed β f u v) k‖ = weight β f k * ‖cyclicHat u k‖ * ‖cyclicHat v k‖ := by
  rw [hat_mixed, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (weight_nonneg hβ _ _), norm_star]

theorem hat_smooth (z φ : ZMod N → ℂ) (m : ℕ) (k : ZMod N) :
    cyclicHat (smooth z φ m) k = ((‖cyclicHat z k‖ : ℝ) : ℂ)^(2*m) * cyclicHat φ k := by
  induction m with
  | zero => simp [smooth]
  | succ m ih =>
    rw [smooth, cyclicHat_conv, cyclicHat_corr, ih,
      show cyclicHat z k * star (cyclicHat z k) =
        ((‖cyclicHat z k‖ : ℝ) : ℂ)^2 from
        (Complex.mul_conj _).trans (by rw [← Complex.sq_norm, Complex.ofReal_pow]),
      show 2 * (m + 1) = 2 + 2 * m by omega, pow_add, mul_assoc]

theorem norm_ten (z φ : ZMod N → ℂ) (k : ZMod N) :
    ‖cyclicHat (smooth z φ 10) k‖ = ‖cyclicHat z k‖^20 * ‖cyclicHat φ k‖ := by
  rw [hat_smooth, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)]

/-- Self means give precisely the positive weighted coefficients, by inversion at zero. -/
theorem self_sum (β : ℝ) (f u : ZMod N → ℂ) :
    (mixed β f u u 0).re = ∑ k, weight β f k * ‖cyclicHat u k‖^2 := by
  rw [cyclic_inversion (mixed β f u u) 0, Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_zero, AddChar.map_zero_eq_one, one_mul, hat_mixed, mul_assoc,
    show cyclicHat u k * star (cyclicHat u k) = (Complex.normSq (cyclicHat u k) : ℂ)
      from Complex.mul_conj _, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.sq_norm]

theorem mixed_total (hβ : 0 ≤ β) (hb : 0 ≤ b)
    (hu : (mixed β f u u 0).re ≤ 8*b) (hv : (mixed β f v v 0).re ≤ 8*b) :
    ∑ k, ‖cyclicHat (mixed β f u v) k‖ ≤ 8*b := by
  rw [self_sum] at hu hv
  simp only [norm_mixed hβ]
  exact mixed_mass_le univ (weight β f) (fun k => ‖cyclicHat u k‖)
    (fun k => ‖cyclicHat v k‖) (8*b) (by positivity) (fun k _ => weight_nonneg hβ _ k) hu hv

theorem smooth_le (hz : HaarProbability z) (φ : ZMod N → ℂ) (k : ZMod N) :
    ‖cyclicHat (smooth z φ 10) k‖ ≤ ‖cyclicHat φ k‖ := by
  rw [norm_ten]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (haar_hat_norm_le hz k))

theorem direct_tail (hm : ∑ k, ‖cyclicHat φ k‖ ≤ 8*b) (z : ZMod N → ℂ) :
    ∑ k ∈ (band z (1/2))ᶜ, ‖cyclicHat (smooth z φ 10) k‖ ≤ (1/2 : ℝ)^20 * (8*b) := by
  calc
    _ ≤ ∑ k ∈ (band z (1/2))ᶜ, (1/2 : ℝ)^20 * ‖cyclicHat φ k‖ := by
      refine sum_le_sum fun k hk => ?_
      rw [norm_ten]
      have h := not_le.mp (mt mem_band.mpr (mem_compl.mp hk))
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) h.le _) (norm_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => norm_nonneg _)).trans hm)
        (by positivity)


/-- Only uncontrolled W₁-frequencies *inside* the X-band need a weight
budget. Everything outside the X-band is covered by the direct tail. -/
theorem sparse_tail (hβ : 0 ≤ β) (hT : 0 < T)
    (hz : HaarProbability z) (hv : HaarProbability v)
    (hm : ∑ k, ‖cyclicHat (mixed β f u v) k‖ ≤ 8*b)
    (hE : energy β f z ≤ T) :
    ∑ k ∈ (band u ((1/10000)/T))ᶜ, ‖cyclicHat (smooth z (mixed β f u v) 10) k‖ ≤
      1/10000 + (1/2 : ℝ)^20 * (8*b) := by
  let S := (band u ((1/10000)/T))ᶜ
  let Ω := band z (1/2)
  rw [← sum_inter_add_sum_sdiff S Ω]
  apply add_le_add
  · have hs : ∑ k ∈ S ∩ Ω, weight β f k ≤ T :=
      (sum_le_sum_of_subset_of_nonneg inter_subset_right
        (fun k _ _ => weight_nonneg hβ f k)).trans hE
    refine le_trans (sum_le_sum (fun k _ => smooth_le hz _ k)) ?_
    simp only [norm_mixed hβ]
    refine small_weight_drop (S ∩ Ω) (weight β f) (fun k => ‖cyclicHat u k‖)
      (fun k => ‖cyclicHat v k‖) T _ hT (by norm_num) (fun k _ => weight_nonneg hβ f k)
      ?_ (fun _ _ => norm_nonneg _) (fun k _ => haar_hat_norm_le hv k) hs
    exact fun k hk => (not_le.mp (mt mem_band.mpr (mem_compl.mp (mem_inter.mp hk).1))).le
  · refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)).trans
      (direct_tail hm z)
    exact fun k hk => mem_compl.mpr (mem_sdiff.mp hk).2

theorem rev_haar (hf : HaarProbability f) :
    HaarProbability (fun y => star (f (-y))) := by
  refine ⟨?_, by rw [cyclicHat_star_rev, hf.2, star_one]⟩
  exact fun x => ⟨by simpa using (hf.1 (-x)).1, by simp [(hf.1 (-x)).2]⟩

theorem commute_outer (w u v : ZMod N → ℂ) :
    cyclicConv w (cyclicConv u v) = cyclicConv u (cyclicConv w v) := by
  rw [← cyclicConv_assoc, cyclicConv_comm w u, cyclicConv_assoc]

theorem rearrange (w : ZMod N → ℂ) (β : ℝ) (f : ZMod N → ℂ) :
    cyclicConv w (base β f) =
      cyclicConv (fun x => star (f (-x))) (fun x => (β : ℂ) * cyclicConv f w x) := by
  apply cyclicHat_injective
  funext k
  rw [cyclicHat_conv, hat_base, cyclicHat_conv, cyclicHat_star_rev, hat_scaled, cyclicHat_conv,
    weight, Complex.ofReal_mul, ← Complex.mul_conj]
  change cyclicHat w k * (↑β * (cyclicHat f k * star (cyclicHat f k))) = _
  ring

/-- Removal of averaging factors is by positivity, not by an illicit division
by the Fourier transform. -/
theorem remove_averages (hf : HaarProbability f) (hu : HaarProbability u)
    (hv : HaarProbability v) (hz : HaarProbability z) (m : ℕ)
    (hmax : ∀ x, β * (cyclicConv f w x).re ≤ a) (x : ZMod N) :
    (cyclicConv w (smooth z (mixed β f u v) m) x).re ≤ a := by
  induction m generalizing x with
  | zero =>
    rw [smooth, mixed, commute_outer, rearrange]
    apply haar_conv_le (haar_conv hu (rev_haar hv))
    intro y
    apply haar_conv_le (rev_haar hf)
    intro k
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] using hmax k
  | succ m ih =>
    rw [smooth, commute_outer]
    exact haar_conv_le (haar_corr_self hz) ih x

/-- A common inequality for the direct and small-energy branches. -/
theorem peak_of_tail (hβ : 0 ≤ β) (hb : 1 ≤ b) (hf : HaarProbability f)
    (hu : HaarProbability u) (hv : HaarProbability v) (hz : HaarProbability z)
    (hw : HaarProbability w)
    (hp : 998/1000*b ≤ (smooth z (mixed β f u v) 10 0).re)
    (hm : ∑ k, ‖cyclicHat (mixed β f u v) k‖ ≤ 8*b)
    (S : Finset (ZMod N)) (hS : ∀ k ∈ S, ‖cyclicHat w k - 1‖ ≤ 1/10000)
    (htail : ∑ k ∈ Sᶜ, ‖cyclicHat (smooth z (mixed β f u v) 10) k‖ ≤
      1/10000 + (1/2 : ℝ)^20 * (8*b)) :
    ∃ x, 9969/10000*b ≤ β * (cyclicConv f w x).re := by
  let F := smooth z (mixed β f u v) 10
  have hB : ∑ k ∈ S, ‖cyclicHat F k‖ ≤ 8*b := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun k _ _ => norm_nonneg _)).trans ?_
    exact (sum_le_sum (fun k _ => smooth_le hz _ k)).trans hm
  have hδ := smoothing_perturbation w F S _ _ _ hw (by norm_num) hS hB htail
  have hδ' := Complex.re_le_norm (F 0 - cyclicConv w F 0)
  rw [Complex.sub_re, norm_sub_rev] at hδ'
  obtain ⟨x, _, hmax⟩ := exists_max_image (univ : Finset (ZMod N))
    (fun y => (cyclicConv f w y).re) ⟨0,mem_univ _⟩
  have hcap : (cyclicConv w F 0).re ≤ β * (cyclicConv f w x).re :=
    remove_averages hf hu hv hz _ (fun y => mul_le_mul_of_nonneg_left
      (hmax y (mem_univ _)) hβ) 0
  change 998/1000*b ≤ (F 0).re at hp
  exact ⟨x, by linarith only [hcap,hδ',hδ,hp,hb]⟩

theorem direct_peak (hβ : 0 ≤ β) (hb : 1 ≤ b)
    (hf : HaarProbability f) (hu : HaarProbability u) (hv : HaarProbability v)
    (hz : HaarProbability z) (hw : HaarProbability w)
    (huu : (mixed β f u u 0).re ≤ 8*b) (hvv : (mixed β f v v 0).re ≤ 8*b)
    (hp : 998/1000*b ≤ (smooth z (mixed β f u v) 10 0).re)
    (hS : ∀ k, 1/2 ≤ ‖cyclicHat z k‖ → ‖cyclicHat w k - 1‖ ≤ 1/10000) :
    ∃ x, 9969/10000*b ≤ β * (cyclicConv f w x).re := by
  have hm := mixed_total hβ (by linarith) huu hvv
  exact peak_of_tail hβ hb hf hu hv hz hw hp hm (band z (1/2))
    (fun k hk => hS k (mem_band.mp hk))
    ((direct_tail hm z).trans (le_add_of_nonneg_left (by norm_num)))

theorem sparse_peak (hβ : 0 ≤ β) (hb : 1 ≤ b)
    (hf : HaarProbability f) (hu : HaarProbability u) (hv : HaarProbability v)
    (hz : HaarProbability z) (hw : HaarProbability w)
    (huu : (mixed β f u u 0).re ≤ 8*b) (hvv : (mixed β f v v 0).re ≤ 8*b)
    (hp : 998/1000*b ≤ (smooth z (mixed β f u v) 10 0).re)
    (hT : 0 < T) (hE : energy β f z ≤ T)
    (hS : ∀ k, (1/10000)/T ≤ ‖cyclicHat u k‖ → ‖cyclicHat w k - 1‖ ≤ 1/10000) :
    ∃ x, 9969/10000*b ≤ β * (cyclicConv f w x).re := by
  have hm := mixed_total hβ (by linarith) huu hvv
  exact peak_of_tail hβ hb hf hu hv hz hw hp hm (band u ((1/10000)/T))
    (fun k hk => hS k (mem_band.mp hk)) (sparse_tail hβ hT hz hv hm hE)

/-- The high-energy alternative on the same Bohr set as the direct route. -/
theorem high_peak (hβ : 0 ≤ β) (hf : HaarProbability f) (hw : HaarProbability w)
    (hS : ∀ k, 1/2 ≤ ‖cyclicHat z k‖ → ‖cyclicHat w k - 1‖ ≤ 1/10000) :
    ∃ x, (1-1/10000)^2 * energy β f z ≤ β * (cyclicConv f w x).re := by
  have hh : ∀ k ∈ band z (1/2), (1-1/10000)^2 ≤ Complex.normSq (cyclicHat w k) := by
    intro k hk
    have hl := norm_sub_norm_le (1:ℂ) (cyclicHat w k)
    rw [norm_one, norm_sub_rev] at hl
    rw [← Complex.sq_norm]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [hS k (mem_band.mp hk)]) _
  obtain ⟨x,hx⟩ := high_mass_increment f w _ hf hw (sq_nonneg _) hh (le_refl _)
  refine ⟨x,?_⟩
  rw [energy]
  simp only [weight, ← mul_sum]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hx hβ


/-- Average with two actual uniform sets. Signs matter for non-symmetric U,V. -/
theorem difference_real (U V : Finset (ZMod N)) (φ : ZMod N → ℂ) (x : ZMod N) :
    (cyclicConv (cyclicCorr (cyclicMu U) (cyclicMu V)) φ x).re =
      (∑ y ∈ U, ∑ z ∈ V, (φ (x-(y-z))).re) / ((U.card : ℝ) * V.card) := by
  rw [cyclicCorr_mu, cyclicConv_assoc, cyclicConv_mu_avg]
  simp only [cyclicConv_mu_avg, reflected, sum_image neg_injective.injOn,
    card_image_of_injective V neg_injective,
    sub_neg_eq_add, ← sum_div, div_div, mul_comm (V.card : ℝ), ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.div_ofReal_re, Complex.re_sum, sub_sub_eq_add_sub]
  congr 1
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  rw [sub_add_eq_add_sub]

theorem uniform_difference_lower (hU : U.Nonempty) (hV : V.Nonempty)
    {x : ZMod N} (h : ∀ y ∈ U, ∀ z ∈ V, a ≤ (φ (x-(y-z))).re) :
    a ≤ (cyclicConv (cyclicCorr (cyclicMu U) (cyclicMu V)) φ x).re := by
  have pU : (0:ℝ) < U.card := by exact_mod_cast card_pos.mpr hU
  have pV : (0:ℝ) < V.card := by exact_mod_cast card_pos.mpr hV
  rw [difference_real, le_div_iff₀ (by positivity)]
  calc
    _ = ∑ _y ∈ U, ∑ _z ∈ V, a := by simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := sum_le_sum (fun y hy => sum_le_sum (fun z hz => h y hy z hz))

/-- The uniform lower bound for each pair of shift tuples implies the
convolution bound by induction, including m=0. -/
theorem smooth_lower (hX : X.Nonempty) (m : ℕ) (x : ZMod N)
    (h : ∀ r s : Fin m → X, a ≤ (φ (x - ∑ i, ((r i).val - (s i).val))).re) :
    a ≤ (smooth (cyclicMu X) φ m x).re := by
  induction m generalizing x with
  | zero =>
    simpa [smooth] using h (Fin.elim0) (Fin.elim0)
  | succ m ih =>
    rw [smooth]
    refine uniform_difference_lower hX hX ?_
    intro y hy z hz
    refine ih _ ?_
    intro r s
    have hh := h (Fin.cons (⟨y,hy⟩ : X) r) (Fin.cons (⟨z,hz⟩ : X) s)
    rw [Fin.sum_univ_succ, ← sub_sub] at hh
    simpa only [Fin.cons_zero, Fin.cons_succ] using hh

/-- Single-variable form of the same two-variable function used by the sifts. -/
def value (A B : Finset (ZMod N)) (x : ZMod N) : ℝ :=
  Sifting.phi A ((A.card : ℝ) / B.card) x 0

theorem base_difference (hA : A.Nonempty) (hB : B.Nonempty) (x y : ZMod N) :
    (base (cyclicBeta B) (cyclicMu A) (x-y)).re =
      Sifting.phi A ((A.card : ℝ) / B.card) x y := by
  rw [base, cyclicBeta_corr_phi hA hB, Complex.ofReal_re]

theorem value_diff (hA : A.Nonempty) (hB : B.Nonempty) (x y : ZMod N) :
    value A B (x-y) = Sifting.phi A ((A.card : ℝ) / B.card) x y := by
  rw [value, ← base_difference hA hB, sub_zero, base_difference hA hB]

theorem mixed_shift (hA : A.Nonempty) (hB : B.Nonempty)
    (U V : Finset (ZMod N)) (r : ZMod N) :
    (mixed (cyclicBeta B) (cyclicMu A) (cyclicMu U) (cyclicMu V) (-r)).re =
      (∑ x ∈ U, ∑ y ∈ V, value A B (x+r-y)) / ((U.card : ℝ) * V.card) := by
  rw [mixed, difference_real]
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [show -r-(x-y) = y-(x+r) by abel, base_difference hA hB, value_diff hA hB,
    Sifting.phi_symm]

theorem mixed_self (hA : A.Nonempty) (hB : B.Nonempty)
    (U : Finset (ZMod N)) :
    (mixed (cyclicBeta B) (cyclicMu A) (cyclicMu U) (cyclicMu U) 0).re =
      (∑ x ∈ U, ∑ y ∈ U, Sifting.phi A ((A.card : ℝ)/B.card) x y) /
        ((U.card : ℝ)*U.card) := by
  simpa only [neg_zero, add_zero, value_diff hA hB] using mixed_shift hA hB U U 0

/-- The ten compensated shifts supply the input peak for the Fourier step. -/
theorem tenfold_real (hA : A.Nonempty) (hB : B.Nonempty)
    (hU : U.Nonempty) (hX : X.Nonempty)
    (h : ∀ r s : Fin 10 → X, 998/1000*b*U.card ≤
      ∑ x ∈ U, (∑ y ∈ V, value A B (x + (∑ i, ((r i).val - (s i).val))-y)) / V.card) :
    998/1000*b ≤ (smooth (cyclicMu X)
      (mixed (cyclicBeta B) (cyclicMu A) (cyclicMu U) (cyclicMu V)) 10 0).re := by
  apply smooth_lower hX
  intro r s
  rw [zero_sub, mixed_shift hA hB, mul_comm (U.card : ℝ), ← div_div,
    le_div_iff₀ (show (0:ℝ) < U.card by exact_mod_cast card_pos.mpr hU), sum_div]
  exact h r s


/-- Composable output of the two sifts and the ten-shift sampling argument. -/
structure Witness (A B U V X : Finset (ZMod N)) (b : ℝ) : Prop where
  hnA : A.Nonempty
  hnB : B.Nonempty
  hnU : U.Nonempty
  hnV : V.Nonempty
  hnX : X.Nonempty
  hb : 1 ≤ b
  hU : (mixed (cyclicBeta B) (cyclicMu A) (cyclicMu U) (cyclicMu U) 0).re ≤ 8*b
  hV : (mixed (cyclicBeta B) (cyclicMu A) (cyclicMu V) (cyclicMu V) 0).re ≤ 8*b
  hpeak : 998/1000*b ≤ (smooth (cyclicMu X)
    (mixed (cyclicBeta B) (cyclicMu A) (cyclicMu U) (cyclicMu V)) 10 0).re

theorem of_shifts (hA : A.Nonempty) (hB : B.Nonempty) (hU : U.Nonempty)
    (hV : V.Nonempty) (hX : X.Nonempty) (hb : 1 ≤ b)
    (hUU : (∑ x ∈ U, ∑ y ∈ U, Sifting.phi A ((A.card : ℝ)/B.card) x y) /
        ((U.card : ℝ)*U.card) ≤ 8*b)
    (hVV : (∑ x ∈ V, ∑ y ∈ V, Sifting.phi A ((A.card : ℝ)/B.card) x y) /
        ((V.card : ℝ)*V.card) ≤ 8*b)
    (h : ∀ r s : Fin 10 → X, 998/1000*b*U.card ≤
      ∑ x ∈ U, (∑ y ∈ V, value A B (x + (∑ i, ((r i).val - (s i).val))-y)) / V.card) :
    Witness A B U V X b :=
  ⟨hA,hB,hU,hV,hX,hb,(mixed_self hA hB U).le.trans hUU,
    (mixed_self hA hB V).le.trans hVV,tenfold_real hA hB hU hX h⟩

def mass (A B X : Finset (ZMod N)) : ℝ :=
  energy (cyclicBeta B) (cyclicMu A) (cyclicMu X)

def Controls (W X : Finset (ZMod N)) (θ : ℝ) : Prop :=
  ∀ k, θ ≤ ‖cyclicHat (cyclicMu X) k‖ → ‖cyclicHat (cyclicMu W) k - 1‖ ≤ 1/10000

def Peak (A B W : Finset (ZMod N)) (a : ℝ) : Prop :=
  ∃ x, a ≤ cyclicBeta B * (cyclicConv (cyclicMu A) (cyclicMu W) x).re

theorem Witness.direct (h : Witness A B U V X b) (hW : W.Nonempty)
    (hS : Controls W X (1/2)) : Peak A B W (9969/10000*b) :=
  direct_peak (cyclicBeta_pos h.hnB).le h.hb (haar_cyclicMu h.hnA) (haar_cyclicMu h.hnU)
    (haar_cyclicMu h.hnV) (haar_cyclicMu h.hnX) (haar_cyclicMu hW) h.hU h.hV h.hpeak hS

theorem Witness.sparse (h : Witness A B U V X b) (hW : W.Nonempty)
    (hT : 0 < T) (hE : mass A B X ≤ T) (hS : Controls W U ((1/10000)/T)) :
    Peak A B W (9969/10000*b) :=
  sparse_peak (cyclicBeta_pos h.hnB).le h.hb (haar_cyclicMu h.hnA) (haar_cyclicMu h.hnU)
    (haar_cyclicMu h.hnV) (haar_cyclicMu h.hnX) (haar_cyclicMu hW) h.hU h.hV h.hpeak hT hE hS

theorem Witness.high (h : Witness A B U V X b) (hW : W.Nonempty)
    (hE : T ≤ mass A B X) (hS : Controls W X (1/2)) :
    Peak A B W ((1-1/10000)^2*T) := by
  obtain ⟨x,hx⟩ := high_peak (cyclicBeta_pos h.hnB).le (haar_cyclicMu h.hnA)
    (haar_cyclicMu hW) (z := cyclicMu X) hS
  exact ⟨x, (mul_le_mul_of_nonneg_left hE (sq_nonneg _)).trans hx⟩

theorem Peak.translate {Λ : Finset (Multiplicative (ZMod N) →* ℂ)} {r : ℝ}
    (h : Peak A B (cyclicBohr Λ r) a) (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ x, a * ((A.card : ℝ)/B.card) ≤ translatedDensity A (cyclicBohr Λ r) x := by
  obtain ⟨x,hx⟩ := h
  have pB : (B.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hB).ne'
  have hβ : cyclicBeta B * ((A.card : ℝ)/B.card) = cyclicBeta A := by
    unfold cyclicBeta
    field_simp
  refine ⟨x, ?_⟩
  rw [← density_conv_bohr hA]
  refine (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (A.card : ℝ)/B.card)).trans ?_
  rw [mul_right_comm, hβ]

end Erdos160.Bands

#print axioms Erdos160.Bands.mixed_total
#print axioms Erdos160.Bands.direct_tail
#print axioms Erdos160.Bands.sparse_tail
#print axioms Erdos160.Bands.of_shifts
#print axioms Erdos160.Bands.Witness.direct
#print axioms Erdos160.Bands.Witness.sparse
#print axioms Erdos160.Bands.Witness.high
#print axioms Erdos160.Bands.Peak.translate

