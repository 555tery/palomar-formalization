module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

/-!
# Local Chang inequality, via a genuine Riesz product

All averages are written as unnormalised finite sums with their cardinalities
shown explicitly. No orthogonality identity is assumed for averages on a Bohr
set. Instead, small coefficients on a support are raised to a high power by
taking products of independent uniform translations.
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped ComplexConjugate Classical

namespace Erdos160.LocalChang


/-- The sharp enough logarithmic minorant for the factors of the product. -/
theorem log_minorant {x : ℝ} (hx : -(1/2) ≤ x) :
    x - x^2 ≤ log (1+x) := by
  rcases le_total 0 x with h | h
  · have hx' : 0 < 1+x := by linarith
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hx')
    rw [le_sub_comm, inv_le_iff_one_le_mul₀ hx']
    nlinarith only [pow_nonneg h 3]
  · let f := fun y : ℝ => log (1+y) - (y-y^2)
    let g := fun y : ℝ => 1/(1+y) - (1-2*y)
    have hder : ∀ y ∈ Set.Icc (-(1/2):ℝ) 0, HasDerivAt f (g y) y := by
      intro y hy
      have hy' : 1+y ≠ 0 := by linarith [hy.1]
      have h := hasDerivAt_id' y
      simpa [f, g, Pi.sub_def, Pi.pow_def] using
        (((h.const_add 1).log hy').sub (h.sub (h.pow 2)))
    have hant : AntitoneOn f (Set.Icc (-(1/2):ℝ) 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Icc _ _)
        (fun y hy => (hder y hy).continuousAt.continuousWithinAt)
        (fun y hy => (hder y (interior_subset hy)).hasDerivWithinAt) ?_
      intro y hy
      rw [interior_Icc] at hy
      have hy' : 0 < 1+y := by linarith [hy.1]
      dsimp [g]
      rw [sub_nonpos, div_le_iff₀ hy']
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg hy.2.le
        (show 0 ≤ 1+2*y by linarith [hy.1])]
    have hc := hant (show x ∈ Set.Icc (-(1/2):ℝ) 0 from ⟨hx,h⟩)
      (show (0:ℝ) ∈ Set.Icc (-(1/2):ℝ) 0 by simp) h
    simpa [f, sub_nonneg] using hc

variable {G : Type*} [CommGroup G]

/-- A common phase for each large coefficient. -/
theorem choose_phase {Y : Finset G} {γ : G →* ℂ} {θ : ℝ}
    (hY : Y.Nonempty) (hθ : 0 < θ)
    (hγ : (Y.card : ℝ) * θ ≤ ‖∑ x ∈ Y, γ x‖) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ (Y.card : ℝ) * θ ≤ ∑ x ∈ Y, (w * γ x).re := by
  let z := ∑ x ∈ Y, γ x
  have hn : (0:ℝ) < Y.card := by exact_mod_cast card_pos.mpr hY
  have hz : 0 < ‖z‖ := (mul_pos hn hθ).trans_le hγ
  refine ⟨conj z / (‖z‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hz, div_self hz.ne']
  · rw [← Complex.re_sum, ← mul_sum]
    change _ ≤ (conj z / (‖z‖ : ℂ) * z).re
    have h0 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
    rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀ _ h0,
      Complex.ofReal_re]
    exact hγ

/-- Riesz product associated to the chosen phases. -/
def riesz (Λ : Finset (G →* ℂ)) (θ : ℝ) (w : (G →* ℂ) → ℂ) (x : G) : ℝ :=
  ∏ γ ∈ Λ, (1 + θ/2 * (w γ * γ x).re)

variable {θ : ℝ} {Λ : Finset (G →* ℂ)} {Y D O : Finset G}
  {w : (G →* ℂ) → ℂ}

theorem factor_abs (hθ : 0 < θ) (hw : ∀ γ ∈ Λ, ‖w γ‖ = 1)
    (hunit : ∀ γ ∈ Λ, ∀ x, ‖γ x‖ = 1) {γ : G →* ℂ} (hγ : γ ∈ Λ) (x : G) :
    |θ/2 * (w γ * γ x).re| ≤ θ/2 := by
  rw [abs_mul, abs_of_pos (by positivity : 0 < θ/2)]
  apply mul_le_of_le_one_right (by positivity)
  exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, hw γ hγ, hunit γ hγ, one_mul])

theorem factor_pos (hθ : 0 < θ) (hθ' : θ ≤ 1) (hw : ∀ γ ∈ Λ, ‖w γ‖ = 1)
    (hunit : ∀ γ ∈ Λ, ∀ x, ‖γ x‖ = 1) {γ : G →* ℂ} (hγ : γ ∈ Λ) (x : G) :
    0 < 1 + θ/2 * (w γ * γ x).re := by
  linarith [(abs_le.mp (factor_abs hθ hw hunit hγ x)).1]

theorem riesz_pos (hθ : 0 < θ) (hθ' : θ ≤ 1) (hw : ∀ γ ∈ Λ, ‖w γ‖ = 1)
    (hunit : ∀ γ ∈ Λ, ∀ x, ‖γ x‖ = 1) (x : G) :
    0 < riesz Λ θ w x := prod_pos fun _ hγ => factor_pos hθ hθ' hw hunit hγ x

omit [CommGroup G] in
/-- Finite Jensen using the tangent at the target, with no division by |Y|. -/
theorem exp_sum_log_lower {p : G → ℝ} {c : ℝ}
    (hp : ∀ x ∈ Y, 0 < p x)
    (hc : Y.card * c ≤ ∑ x ∈ Y, log (p x)) :
    Y.card * exp c ≤ ∑ x ∈ Y, p x := by
  calc
    _ ≤ exp c * ∑ x ∈ Y, (log (p x) - c + 1) := by
      rw [sum_add_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul,
        nsmul_eq_mul, mul_one, mul_comm (Y.card : ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith only [hc]) (exp_pos _).le
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro x hx
      refine (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos c).le).trans ?_
      rw [← exp_add, add_sub_cancel, exp_log (hp x hx)]

/-- Large-coefficient lower bound for the average of the Riesz product. -/
theorem riesz_lower (hθ : 0 < θ) (hθ' : θ ≤ 1) (hw : ∀ γ ∈ Λ, ‖w γ‖ = 1)
    (hunit : ∀ γ ∈ Λ, ∀ x, ‖γ x‖ = 1)
    (hc : ∀ γ ∈ Λ, (Y.card : ℝ) * θ ≤ ∑ x ∈ Y, (w γ * γ x).re) :
    (Y.card : ℝ) * exp (Λ.card * θ^2 / 4) ≤ ∑ x ∈ Y, riesz Λ θ w x := by
  apply exp_sum_log_lower (fun x _ => riesz_pos hθ hθ' hw hunit x)
  simp only [riesz, log_prod (fun γ hγ => (factor_pos hθ hθ' hw hunit hγ _).ne')]
  rw [sum_comm]
  calc
    _ = ∑ _γ ∈ Λ, ((Y.card : ℝ) * (θ^2 / 4)) := by
      rw [sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro γ hγ
      calc
        _ ≤ ∑ x ∈ Y, (θ/2 * (w γ * γ x).re - (θ/2)^2) := by
          rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
          nlinarith only [mul_le_mul_of_nonneg_left (hc γ hγ) hθ.le]
        _ ≤ _ := by
          apply sum_le_sum
          intro x _
          have ha := factor_abs hθ hw hunit hγ x
          have hs := sq_le_sq.mpr (ha.trans (le_abs_self _))
          exact (sub_le_sub_left hs _).trans (log_minorant (by linarith [(abs_le.mp ha).1]))


section Signs

variable {I : Type*}

def signedValue (s p : Finset I) (z : I → ℂ) : ℂ :=
  (∏ i ∈ p, z i) * ∏ i ∈ s \ p, conj (z i)

theorem signed_mul (s p : Finset I) (z z' : I → ℂ) :
    signedValue s p (fun i => z i * z' i) =
      signedValue s p z * signedValue s p z' := by
  simp only [signedValue, map_mul, prod_mul_distrib]
  ring

theorem norm_signed {s p : Finset I} (hp : p ⊆ s) {z : I → ℂ}
    (hu : ∀ i ∈ s, ‖z i‖ = 1) : ‖signedValue s p z‖ = 1 := by
  simp only [signedValue, norm_mul, norm_prod, Complex.norm_conj]
  rw [mul_comm, prod_sdiff hp]
  exact prod_eq_one hu

end Signs

/-- Signed product of distinct characters, positive on p and negative on s minus p. -/
def signedChar (s p : Finset (G →* ℂ)) : G →* ℂ where
  toFun x := signedValue s p (fun γ => γ x)
  map_one' := by simp [signedValue]
  map_mul' x y := by
    simpa only [map_mul] using signed_mul s p (fun γ => γ x) (fun γ => γ y)

def Dissociated (D : Finset G) (Λ : Finset (G →* ℂ)) : Prop :=
  ∀ s ⊆ Λ, s.Nonempty → ∀ p ⊆ s,
    ‖∑ x ∈ D, signedChar s p x‖ ≤ (D.card : ℝ) / 2

def shift {t : ℕ} (u : Fin t → D) : G := ∏ j, (u j : G)

theorem shifted_sum (t : ℕ) (D : Finset G) (χ : G →* ℂ) (x : G) :
    (∑ u : Fin t → D, χ (x * shift u)) = χ x * (∑ y ∈ D, χ y)^t := by
  simp only [shift, map_mul, map_prod]
  rw [← mul_sum, ← Fintype.prod_sum (κ := fun _ : Fin t => D)
    (fun _ y => χ (y : G))]
  simp only [sum_coe_sort, prod_const, card_univ, Fintype.card_fin]

theorem shifted_bound (t : ℕ) (hD : Dissociated D Λ)
    (hunit : ∀ γ ∈ Λ, ∀ x, ‖γ x‖ = 1) (x : G)
    {s p : Finset (G →* ℂ)} (hs : s ⊆ Λ) (hs' : s.Nonempty) (hp : p ⊆ s) :
    ‖∑ u : Fin t → D, signedChar s p (x * shift u)‖ ≤ ((D.card : ℝ)/2)^t := by
  have hn : ‖signedChar s p x‖ = 1 :=
    norm_signed hp (fun i hi => hunit i (hs hi) x)
  rw [shifted_sum, norm_mul, norm_pow, hn, one_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (hD s hs hs' p hp) _

/-- Expand over the two sign choices per active index, not over all group elements. -/
theorem signed_expansion (s : Finset (G →* ℂ)) (θ : ℝ) (w : (G →* ℂ) → ℂ) (x : G) :
    ((∏ γ ∈ s, (θ/2 * (w γ * γ x).re) : ℝ) : ℂ) =
    ((θ / 4 : ℝ) : ℂ)^s.card *
       ∑ p ∈ s.powerset, signedValue s p w * signedChar s p x := by
  calc
    _ = ∏ γ ∈ s, ((θ/4 : ℝ) : ℂ) * (w γ * γ x + conj (w γ * γ x)) := by
      rw [Complex.ofReal_prod]
      refine prod_congr rfl fun γ _ => ?_
      rw [Complex.add_conj]
      push_cast
      ring
    _ = _ := by
      rw [prod_mul_distrib, prod_const, prod_add]
      congr 1
      refine sum_congr rfl fun p _ => ?_
      exact signed_mul s p w (fun γ => γ x)

theorem monomial_bound (t : ℕ) (hθ : 0 < θ) (hw : ∀ γ ∈ Λ, ‖w γ‖ = 1)
    (hD : Dissociated D Λ) (hunit : ∀ γ ∈ Λ, ∀ x, ‖γ x‖ = 1) (x : G)
    {s : Finset (G →* ℂ)} (hs : s ⊆ Λ) (hs' : s.Nonempty) :
    (∑ u : Fin t → D, ∏ γ ∈ s, (θ/2 * (w γ * γ (x * shift u)).re)) ≤
      ((D.card : ℝ)/2)^t * (θ/2)^s.card := by
  let c := ((D.card : ℝ)/2)^t
  have h : ‖∑ p ∈ s.powerset, signedValue s p w *
      ∑ u : Fin t → D, signedChar s p (x * shift u)‖ ≤ (2:ℝ)^s.card * c := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _p ∈ s.powerset, c := by
        refine sum_le_sum fun p hp => ?_
        have hps := mem_powerset.mp hp
        rw [norm_mul, norm_signed hps (fun i hi => hw i (hs hi)), one_mul]
        exact shifted_bound t hD hunit x hs hs' hps
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_powerset]; push_cast; rfl
  let v := ∑ u : Fin t → D, ∏ γ ∈ s, (θ/2 * (w γ * γ (x * shift u)).re)
  calc
    v ≤ ‖(v : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ _ := by
      dsimp only [v]
      rw [Complex.ofReal_sum]
      simp only [signed_expansion]
      rw [← mul_sum, sum_comm]
      simp only [← mul_sum]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos
        (show 0 < θ/4 by positivity)]
      refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (θ/4)^s.card)).trans ?_
      rw [← mul_assoc, ← mul_pow]
      dsimp only [c]
      rw [show θ / 4 * 2 = θ / 2 by ring, mul_comm]


/-- The nonconstant terms have total weight ≤ (3/2)^|Λ| before attenuation.
The average is over products of t independent translations in D. -/
theorem riesz_upper (t : ℕ) (hθ : 0 < θ) (hθ' : θ ≤ 1) (hw : ∀ γ ∈ Λ, ‖w γ‖ = 1)
    (hD : Dissociated D Λ) (hunit : ∀ γ ∈ Λ, ∀ x, ‖γ x‖ = 1) (x : G) :
    (∑ u : Fin t → D, riesz Λ θ w (x * shift u)) ≤
      (D.card : ℝ)^t + ((D.card : ℝ)/2)^t * (3/2)^Λ.card := by
  simp only [riesz, prod_one_add]
  rw [sum_comm]
  calc
    _ ≤ ∑ s ∈ Λ.powerset, ((if s = ∅ then (D.card : ℝ)^t else 0) +
        ((D.card : ℝ)/2)^t * (θ/2)^s.card) := by
      refine sum_le_sum fun s hs => ?_
      split
      · rename_i he
        subst s
        simp only [prod_empty, sum_const, card_univ, Fintype.card_fun, Fintype.card_coe,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_one]
        exact le_add_of_nonneg_right (by positivity)
      · rename_i he
        rw [zero_add]
        exact monomial_bound t hθ hw hD hunit x (mem_powerset.mp hs) (nonempty_iff_ne_empty.mpr he)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      have hsum : (∑ s ∈ Λ.powerset, (θ/2)^s.card) = (1 + θ/2)^Λ.card := by
        simpa only [prod_const] using (prod_one_add (f := fun _ => θ/2) Λ).symm
      rw [hsum]
      simp only [sum_ite_eq', empty_mem_powerset, if_true]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (show 1 + θ/2 ≤ 3/2 by linarith) _) (by positivity))

theorem riesz_upper_card (t : ℕ) (hθ : 0 < θ) (hθ' : θ ≤ 1) (hw : ∀ γ ∈ Λ, ‖w γ‖ = 1)
    (hD : Dissociated D Λ) (hunit : ∀ γ ∈ Λ, ∀ x, ‖γ x‖ = 1)
    (hcard : Λ.card = t) (x : G) :
    (∑ u : Fin t → D, riesz Λ θ w (x * shift u)) ≤ (D.card : ℝ)^t * 2 := by
  refine (riesz_upper t hθ hθ' hw hD hunit x).trans ?_
  rw [hcard, ← mul_pow, show (D.card : ℝ)/2 * (3/2) = D.card * (3/4:ℝ) by ring, mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_left
    (pow_le_one₀ (n := t) (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num))
      (show 0 ≤ (D.card : ℝ)^t by positivity)]

/-- Translate by z⁻¹ to compare the Y-sum to an enlarged outer set. -/
theorem translated_sum_le (z : G) (f : G → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hO : ∀ y ∈ Y, y * z⁻¹ ∈ O) :
    (∑ y ∈ Y, f y) ≤ ∑ x ∈ O, f (x*z) := by
  have hh : Y.image (fun y => y * z⁻¹) ⊆ O := image_subset_iff.mpr hO
  have he : Set.InjOn (fun y => y * z⁻¹) (↑Y : Set G) := fun _ _ _ _ h => mul_right_cancel h
  have h := sum_le_sum_of_subset_of_nonneg (f := fun x => f (x*z)) hh
    (fun x _ _ => hf _)
  rw [sum_image he] at h
  simpa only [inv_mul_cancel_right] using h

/-- Assemble the translated average. Only geometric support and an upper
bound on the size of O are used; no inequality of densities is assumed. -/
theorem riesz_domination (t : ℕ) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hw : ∀ γ ∈ Λ, ‖w γ‖ = 1)
    (hD : Dissociated D Λ) (hunit : ∀ γ ∈ Λ, ∀ x, ‖γ x‖ = 1)
    (hcard : Λ.card = t) (hD' : D.Nonempty)
    (hO : ∀ u : Fin t → D, ∀ y ∈ Y, y * (shift u)⁻¹ ∈ O) :
    (∑ y ∈ Y, riesz Λ θ w y) ≤ (O.card : ℝ) * 2 := by
  have hn : (0:ℝ) < D.card := by exact_mod_cast card_pos.mpr hD'
  apply le_of_mul_le_mul_left _ (pow_pos hn t)
  calc
    _ = ∑ _u : Fin t → D, ∑ y ∈ Y, riesz Λ θ w y := by
      simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_coe,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    _ ≤ ∑ u : Fin t → D, ∑ x ∈ O, riesz Λ θ w (x * shift u) := by
      exact sum_le_sum fun u _ => translated_sum_le (shift u) _
        (fun x => (riesz_pos hθ hθ' hw hunit x).le) (hO u)
    _ ≤ ∑ _x ∈ O, (D.card : ℝ)^t * 2 := by
      rw [sum_comm]
      exact sum_le_sum fun x _ => riesz_upper_card t hθ hθ' hw hD hunit hcard x
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring


theorem spectral_size (ξ : ℝ) (t : ℕ) (hY : Y.Nonempty) (hD : D.Nonempty)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hξ : 0 < ξ) (hξ' : ξ ≤ 1)
    (ht : 8 / θ^2 * log (4/ξ) ≤ (t:ℝ))
    (hunit : ∀ γ ∈ Λ, ∀ x, ‖γ x‖ = 1)
    (hspec : ∀ γ ∈ Λ, (Y.card : ℝ) * θ ≤ ‖∑ x ∈ Y, γ x‖)
    (hO : ∀ u : Fin t → D, ∀ y ∈ Y, y * (shift u)⁻¹ ∈ O)
    (hξO : ξ * O.card ≤ 2 * Y.card)
    (hind : Dissociated D Λ) : Λ.card < t := by
  by_contra! h
  obtain ⟨s,hs,hc⟩ := exists_subset_card_eq h
  have hud : ∀ γ ∈ s, ∀ x, ‖γ x‖ = 1 := fun γ hγ => hunit γ (hs hγ)
  have hind' : Dissociated D s := fun T hT => hind T (hT.trans hs)
  choose! w hw hav using (fun γ hγ => choose_phase hY hθ (hspec γ (hs hγ)))
  have hb := (riesz_lower hθ hθ' hw hud hav).trans
    (riesz_domination t hθ hθ' hw hind' hud hc hD hO)
  rw [hc] at hb
  have hlog : 0 < log (4/ξ) := log_pos ((one_lt_div hξ).mpr (by linarith))
  have hbig : 4/ξ < exp (t * θ^2 / 4) := by
    rw [← Real.log_lt_log_iff (by positivity) (exp_pos _), log_exp]
    have h' := mul_le_mul_of_nonneg_right ht (sq_nonneg θ)
    rw [mul_right_comm _ (log (4/ξ)), div_mul_cancel₀ _ (by positivity : θ^2 ≠ 0)] at h'
    linarith
  have hn : (0:ℝ) < Y.card := by exact_mod_cast card_pos.mpr hY
  have hk := (mul_lt_mul_of_pos_left hbig hn).trans_le hb
  rw [← mul_div_assoc, div_lt_iff₀ hξ] at hk
  linarith only [hk, hξO]

/-- Any finite spectrum admits a maximal dissociated subfamily.
No choice over an infinite space of candidate families is needed. -/
theorem maximal_dissociated (D : Finset G) (S : Finset (G →* ℂ)) :
    ∃ Γ ⊆ S, Dissociated D Γ ∧ ∀ γ ∈ S, γ ∉ Γ → ¬Dissociated D (insert γ Γ) := by
  let C := S.powerset.filter (Dissociated D)
  have hc : C.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, ?_⟩⟩
    intro s hs hs'
    obtain ⟨x,hx⟩ := hs'
    exact False.elim (notMem_empty _ (hs hx))
  obtain ⟨Γ,hΓ,hmax⟩ := exists_max_image C card hc
  obtain ⟨hΓS,hi⟩ := mem_filter.mp hΓ
  have hsub := mem_powerset.mp hΓS
  refine ⟨Γ,hsub,hi,?_⟩
  intro γ hγ hn h
  have hh := hmax (insert γ Γ) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hγ hsub),h⟩)
  rw [card_insert_of_notMem hn] at hh
  omega


theorem prod_close {I : Type*} (s : Finset I) (z : I → ℂ) (η : ℝ)
    (hu : ∀ i ∈ s, ‖z i‖ = 1) (hz : ∀ i ∈ s, ‖1 - z i‖ ≤ η) :
    ‖1 - ∏ i ∈ s, z i‖ ≤ (s.card : ℝ) * η := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs := ih (fun j hj => hu j (mem_insert_of_mem hj))
      (fun j hj => hz j (mem_insert_of_mem hj))
    rw [prod_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      show 1 - z i * (∏ j ∈ s, z j) = 1 - z i + z i * (1 - ∏ j ∈ s, z j) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hu i (mem_insert_self _ _), one_mul]
    linarith only [hs,hz i (mem_insert_self _ _)]

theorem signed_to_original {γ : G →* ℂ} {s p : Finset (G →* ℂ)}
    (hp : p ⊆ s) (hγ : γ ∈ s) (x : G) (η δ : ℝ)
    (hu : ∀ μ ∈ s, ‖μ x‖ = 1)
    (hclose : ∀ μ ∈ s.erase γ, ‖1-μ x‖ ≤ η)
    (hres : ‖1-signedChar s p x‖ ≤ δ) :
    ‖1-γ x‖ ≤ δ + ((s.erase γ).card : ℝ) * η := by
  let z := fun μ : G →* ℂ => if μ ∈ p then μ x else conj (μ x)
  have he : signedChar s p x = ∏ μ ∈ s, z μ := by
    change signedValue s p (fun μ => μ x) = _
    dsimp only [z, signedValue]
    rw [prod_ite, filter_mem_eq_inter, filter_notMem_eq_sdiff, inter_eq_right.mpr hp]
  have hu' : ∀ μ ∈ s, ‖z μ‖ = 1 := by
    intro μ hμ
    dsimp only [z]
    split <;> simp only [Complex.norm_conj, hu μ hμ]
  have hs : ∀ μ, ‖1-z μ‖ = ‖1-μ x‖ := by
    intro μ
    dsimp only [z]
    split
    · rfl
    · simpa only [map_sub, map_one] using Complex.norm_conj (1-μ x)
  have hh := prod_close (s.erase γ) z η
    (fun μ hμ => hu' μ (erase_subset _ _ hμ))
    (fun μ hμ => (hs μ).le.trans (hclose μ hμ))
  rw [← hs γ, show 1-z γ = (1-signedChar s p x) +
      z γ * ((∏ μ ∈ s.erase γ, z μ)-1) by rw [he, ← mul_prod_erase _ _ hγ]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, hu' γ hγ, one_mul, norm_sub_rev _ 1]
  exact add_le_add hres hh

/-- Finite local Chang: choose fewer than t large frequencies, and reduce
every other large frequency to these and the half-spectrum of D.
The hypotheses on O are the only required geometric input. -/
theorem local_chang (S : Finset (G →* ℂ)) (ξ τ : ℝ) (t : ℕ)
    (hY : Y.Nonempty) (hD : D.Nonempty) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hτ : 0 ≤ τ)
    (ht : 8 / θ^2 * log (4/ξ) ≤ (t:ℝ))
    (hunit : ∀ γ ∈ S, ∀ x, ‖γ x‖ = 1)
    (hspec : ∀ γ ∈ S, (Y.card : ℝ) * θ ≤ ‖∑ x ∈ Y, γ x‖)
    (hO : ∀ u : Fin t → D, ∀ y ∈ Y, y * (∏ j, (u j : G))⁻¹ ∈ O)
    (hξO : ξ * O.card ≤ 2 * Y.card) :
    ∃ Γ ⊆ S, Γ.card < t ∧ ∀ x : G,
      (∀ γ ∈ Γ, ‖1-γ x‖ ≤ τ/(2*(t:ℝ))) →
      (∀ χ : G →* ℂ, (D.card : ℝ)/2 < ‖∑ y ∈ D, χ y‖ → ‖1-χ x‖ ≤ τ/2) →
      ∀ γ ∈ S, ‖1-γ x‖ ≤ τ := by
  obtain ⟨Γ,hΓ,hi,hm⟩ := maximal_dissociated D S
  have hc := spectral_size ξ t hY hD hθ hθ' hξ hξ' ht
    (fun γ hγ => hunit γ (hΓ hγ)) (fun γ hγ => hspec γ (hΓ hγ)) hO hξO hi
  refine ⟨Γ,hΓ,hc,?_⟩
  intro x hnear hres γ hγ
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have ht0 : (0:ℝ) < t := by linarith
  by_cases h : γ ∈ Γ
  · refine (hnear γ h).trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left ht1 hτ,hτ]
  have hnot := hm γ hγ h
  unfold Dissociated at hnot
  push Not at hnot
  obtain ⟨s,hs,hs',p,hp,hbad⟩ := hnot
  have hγs : γ ∈ s := by
    by_contra hn
    have hsub := subset_insert_iff.mp hs
    rw [erase_eq_of_notMem hn] at hsub
    exact not_lt_of_ge (hi s hsub hs' p hp) hbad
  have hsub := subset_insert_iff.mp hs
  have hsn := hs.trans (insert_subset hγ hΓ)
  refine (signed_to_original hp hγs x (τ/(2*(t:ℝ))) (τ/2)
    (fun μ hμ => hunit μ (hsn hμ) x)
    (fun μ hμ => hnear μ (hsub hμ)) (hres _ hbad)).trans ?_
  have hcnt : ((s.erase γ).card : ℝ) ≤ t :=
    by exact_mod_cast ((card_le_card hsub).trans hc.le)
  calc
    _ ≤ τ/2 + t * (τ/(2*(t:ℝ))) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hcnt (by positivity))
    _ = _ := by field_simp; ring

end Erdos160.LocalChang

#print axioms Erdos160.LocalChang.riesz_lower
#print axioms Erdos160.LocalChang.riesz_upper
#print axioms Erdos160.LocalChang.riesz_domination
#print axioms Erdos160.LocalChang.spectral_size
#print axioms Erdos160.LocalChang.local_chang

