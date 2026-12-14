module

public import Erdos160.BohrRegularity
public import Mathlib.Tactic

/-!
# Geometric component of the local Chang lemma

For a regular Bohr set, its half-spectrum is approximately annihilated
on a quantitatively smaller Bohr set. Character sums here are unnormalized.
-/

@[expose] public section

namespace Erdos160

open Finset

variable {G : Type*} [CommGroup G] [Finite G]

noncomputable def bohrFin (Λ : Finset (G →* ℂ)) (r : ℝ) : Finset G :=
  (Set.toFinite (bohr Λ r)).toFinset

@[simp] theorem mem_bohrFin {Λ : Finset (G →* ℂ)} {r : ℝ} {x : G} :
    x ∈ bohrFin Λ r ↔ x ∈ bohr Λ r :=
  Set.Finite.mem_toFinset _

@[simp] theorem card_bohrFin (Λ : Finset (G →* ℂ)) (r : ℝ) :
    (bohrFin Λ r).card = (bohr Λ r).ncard :=
  (Set.ncard_eq_toFinset_card _ _).symm

theorem norm_char_diff_of_subset (γ : G →* ℂ) {A B : Finset G} (h : A ⊆ B) :
    ‖(∑ y ∈ B, γ y) - (∑ y ∈ A, γ y)‖ ≤ (B.card:ℝ) - A.card := by
  classical
  rw [← eq_sub_iff_add_eq.mpr (sum_sdiff (f := fun y => γ y) h)]
  refine (norm_sum_le _ _).trans ?_
  simp only [finite_char_norm_one, sum_const, nsmul_eq_mul, mul_one, card_sdiff_of_subset h,
    Nat.cast_sub (card_le_card h), le_refl]

theorem norm_char_diff_of_shift (γ : G →* ℂ) {A B : Finset G} {x : G} (ha : A ⊆ B)
    (hx : ∀ y ∈ A, x*y ∈ B) :
    ‖1-γ x‖ * ‖∑ y ∈ A, γ y‖ ≤ 2*((B.card : ℝ)-A.card) := by
  let e := (Equiv.mulLeft x).toEmbedding
  have he : A.map e ⊆ B := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
    exact hx y hy
  have hsum : ∑ y ∈ A.map e, γ y = γ x * ∑ y ∈ A, γ y := by
    rw [sum_map, mul_sum]
    exact sum_congr rfl fun y _ => map_mul γ x y
  have h₁ := norm_char_diff_of_subset γ ha
  have h₂ := norm_char_diff_of_subset γ he
  rw [card_map] at h₂
  rw [← norm_mul, sub_mul, one_mul, ← hsum, two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ y ∈ B, γ y) _).trans ?_
  rw [norm_sub_rev (∑ y ∈ A, γ y)]
  exact add_le_add h₁ h₂

/-- Explicit control of the half-spectrum by regularity alone. -/
theorem regular_half_spectrum {Λ : Finset (G →* ℂ)} {r u : ℝ}
    (h : BohrRegular Λ r) (hu : 0 ≤ u) (hs : 2048 * bohrRank Λ * u ≤ 1)
    {γ : G →* ℂ} (hγ : ((bohrFin Λ r).card : ℝ) / 2 ≤ ‖∑ y ∈ bohrFin Λ r, γ y‖)
    {x : G} (hx : x ∈ bohr Λ (u*r)) :
    ‖1-γ x‖ ≤ 8192 * bohrRank Λ * u := by
  have hr := h.1
  have hsub : bohrFin Λ r ⊆ bohrFin Λ ((1+u)*r) :=
    fun _ hy => mem_bohrFin.mpr (bohr_mono_radius (by nlinarith : r ≤ (1+u)*r) (mem_bohrFin.mp hy))
  have hshift : ∀ y ∈ bohrFin Λ r, x*y ∈ bohrFin Λ ((1+u)*r) := by
    intro y hy
    rw [mem_bohrFin, show (1+u)*r = u*r+r by ring]
    exact bohr_mul hx (mem_bohrFin.mp hy) (fun _ _ => finite_char_norm_one _)
  have hc := norm_char_diff_of_shift γ hsub hshift
  have hμ := (abs_le.mp (h.2 u (by rwa [abs_of_nonneg hu]))).2
  rw [abs_of_nonneg hu] at hμ
  rw [card_bohrFin, card_bohrFin] at hc
  rw [card_bohrFin] at hγ
  apply le_of_mul_le_mul_right _ (bohr_card_pos Λ hr.le)
  nlinarith [mul_le_mul_of_nonneg_left hγ (norm_nonneg (1-γ x))]

/-- At relative radius τ/(16384*d), the error is at most τ/2. -/
theorem regular_half_spectrum_at {Λ : Finset (G →* ℂ)} {r τ : ℝ}
    (h : BohrRegular Λ r) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    {γ : G →* ℂ} (hγ : ((bohrFin Λ r).card : ℝ) / 2 ≤ ‖∑ y ∈ bohrFin Λ r, γ y‖)
    {x : G} (hx : x ∈ bohr Λ (τ/(16384 * bohrRank Λ)*r)) :
    ‖1-γ x‖ ≤ τ/2 := by
  have hd : 0 < bohrRank Λ := lt_of_lt_of_le zero_lt_one (one_le_bohrRank _)
  refine (regular_half_spectrum h (by positivity) ?_ hγ hx).trans ?_
  · field_simp
    linarith
  · field_simp
    linarith

theorem bohr_prod {Λ : Finset (G →* ℂ)} {r : ℝ} {ι : Type*} (s : Finset ι)
    (u : ι → G) (hu : ∀ i, u i ∈ bohr Λ r) :
    (∏ i ∈ s, u i) ∈ bohr Λ (s.card * r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, card_empty, Nat.cast_zero, zero_mul]; exact bohr_one le_rfl
  | @insert j s hj ih =>
    rw [prod_insert hj, card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm]
    exact bohr_mul (hu j) ih (fun _ _ => finite_char_norm_one _)

omit [Finite G] in
theorem bohr_rank_pos (Λ : Finset (G →* ℂ)) : 0 < bohrRank Λ :=
  lt_of_lt_of_le zero_lt_one (one_le_bohrRank _)

/-- Regular D₁ of controlled radius and the slightly enlarged O required for
averaging t shifts. All inclusions and cardinality comparisons are explicit. -/
theorem chang_input {Λ : Finset (G →* ℂ)} {r ξ : ℝ} {Y : Finset G} {t : ℕ}
    (h : BohrRegular Λ r) (ht : 0 < t) (hξ : 0 < ξ) (hY : Y ⊆ bohrFin Λ r)
    (hden : ξ * (bohrFin Λ r).card ≤ Y.card) :
    ∃ (ρ : ℝ) (O : Finset G), BohrRegular Λ ρ ∧
      r / (4096 * bohrRank Λ * t) ≤ ρ ∧ (t:ℝ) * ρ ≤ r ∧
      (∀ u : Fin t → bohrFin Λ ρ, ∀ y ∈ Y, y * (∏ j, (u j : G))⁻¹ ∈ O) ∧
      ξ * O.card ≤ 2 * Y.card := by
  have hd := bohr_rank_pos Λ
  have hr := h.1
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  let v : ℝ := 1 / (2048 * bohrRank Λ)
  have hv : 0 < v := by unfold v; positivity
  have hv' : v ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith [one_le_bohrRank Λ])
  have hv'' : 2048 * bohrRank Λ * |v| = 1 := by
    rw [abs_of_pos hv]; unfold v; field_simp
  obtain ⟨a,⟨ha,ha'⟩,hreg⟩ := bohr_regularize Λ (by positivity : 0 < v*r/t)
  have hrad : (t:ℝ) * (a*(v*r/t)) ≤ v*r := by
    rw [show (t:ℝ)*(a*(v*r/t)) = a*(v*r) by field_simp]
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  refine ⟨_, bohrFin Λ ((1+v)*r), hreg, ?_, hrad.trans (mul_le_of_le_one_left hr.le hv'), ?_, ?_⟩
  · unfold v
    field_simp
    linarith
  · intro u y hy
    have hu := bohr_prod univ (fun j => (u j : G)) (fun j => mem_bohrFin.mp (u j).property)
    rw [card_univ, Fintype.card_fin] at hu
    have hu' := bohr_inv (bohr_mono_radius hrad hu) (fun _ _ => finite_char_norm_one _)
    rw [mem_bohrFin, add_mul, one_mul]
    exact bohr_mul (mem_bohrFin.mp (hY hy)) hu' (fun _ _ => finite_char_norm_one _)
  · have hsize := (abs_le.mp (h.2 v hv''.le)).2
    rw [hv'', one_mul] at hsize
    rw [card_bohrFin] at hden ⊢
    linarith [mul_le_mul_of_nonneg_left hsize hξ.le]

private theorem chang_radii {d t r τ ρ b : ℝ}
    (hd : 1 ≤ d) (ht : 1 ≤ t) (hr : 0 < r) (hr' : r ≤ 1)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hρ : 0 < ρ)
    (hlo : r/(4096*d*t) ≤ ρ) (hhi : t*ρ ≤ r)
    (hb : 5/8 ≤ b) (hb' : b ≤ 7/8) :
    τ*r/(134217728*d^2*t) ≤ b*(τ/(16384*d)*ρ) ∧
    b*(τ/(16384*d)*ρ) ≤ τ/(16384*d)*ρ ∧
    τ/(16384*d)*ρ ≤ r ∧ τ/(16384*d)*ρ ≤ τ/(2*t) := by
  have hd' : 0 < d := by linarith
  have ht' : 0 < t := by linarith
  have hmid : ρ ≤ r := (le_mul_of_one_le_left hρ.le ht).trans hhi
  refine ⟨?_, mul_le_of_le_one_left (by positivity) (by linarith), ?_, ?_⟩
  · calc
      _ = (1/2:ℝ)*(τ/(16384*d)*(r/(4096*d*t))) := by field_simp; ring
      _ ≤ _ := mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hlo (by positivity))
        (by positivity) (by linarith)
  · refine (mul_le_of_le_one_left hρ.le ?_).trans hmid
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  · field_simp
    linarith

/-- Turn spectral extraction into a regular Bohr refinement. The output
characters include the old frequencies and at most t additional ones. -/
theorem chang_refine {Λ Γ S : Finset (G →* ℂ)} {r τ ρ : ℝ} {t : ℕ}
    (hr : 0 < r) (hr' : r ≤ 1) (hτ : 0 < τ) (hτ' : τ ≤ 1) (ht : 0 < t)
    (h : BohrRegular Λ ρ) (hlo : r/(4096 * bohrRank Λ * t) ≤ ρ)
    (hhi : (t:ℝ) * ρ ≤ r) (hcard : Γ.card < t)
    (he : ∀ x : G, (∀ γ ∈ Γ, ‖1-γ x‖ ≤ τ/(2*(t:ℝ))) →
        (∀ χ : G →* ℂ, ((bohrFin Λ ρ).card : ℝ)/2 < ‖∑ y ∈ bohrFin Λ ρ, χ y‖ →
          ‖1-χ x‖ ≤ τ/2) → ∀ γ ∈ S, ‖1-γ x‖ ≤ τ) :
    ∃ (Λ' : Finset (G →* ℂ)) (r' : ℝ), Λ ⊆ Λ' ∧ Λ'.card ≤ Λ.card + t ∧
      BohrRegular Λ' r' ∧ r' ≤ r ∧ τ*r/(134217728*(bohrRank Λ)^2*t) ≤ r' ∧
      bohrFin Λ' r' ⊆ bohrFin Λ r ∧ ∀ x ∈ bohrFin Λ' r', ∀ γ ∈ S, ‖1-γ x‖ ≤ τ := by
  classical
  have hd := bohr_rank_pos Λ
  have hρ := h.1
  obtain ⟨b, ⟨hb,hb'⟩,hreg⟩ := bohr_regularize (Λ ∪ Γ)
    (by positivity : 0 < τ/(16384*bohrRank Λ)*ρ)
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  obtain ⟨hl,hu,hu',hu''⟩ := chang_radii (one_le_bohrRank Λ) ht' hr hr' hτ hτ' hρ hlo hhi hb hb'
  have hsub : bohr (Λ ∪ Γ) (b*(τ/(16384*bohrRank Λ)*ρ)) ⊆ bohr Λ (τ/(16384*bohrRank Λ)*ρ) :=
    fun _ hx γ hγ => (hx γ (mem_union_left Γ hγ)).trans hu
  refine ⟨_,_,subset_union_left, (card_union_le _ _).trans (Nat.add_le_add_left hcard.le _),
    hreg, hu.trans hu', hl, ?_, ?_⟩
  · exact fun _ hx => mem_bohrFin.mpr (bohr_mono_radius hu' (hsub (mem_bohrFin.mp hx)))
  · intro x hx
    refine he x (fun γ hγ => (mem_bohrFin.mp hx γ (mem_union_right Λ hγ)).trans (hu.trans hu'')) ?_
    exact fun _ hχ => regular_half_spectrum_at h hτ hτ' hχ.le (hsub (mem_bohrFin.mp hx))

end Erdos160

#print axioms Erdos160.regular_half_spectrum_at
#print axioms Erdos160.chang_input
#print axioms Erdos160.chang_refine
