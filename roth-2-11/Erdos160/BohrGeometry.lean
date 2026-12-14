module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

/-!
# Bohr neighborhood geometry for the Erdős 160 candidate

Exact geometric inclusions for finite-character Bohr neighborhoods. This
file does not prove regularity, the volume bound, or local Chang.
-/

@[expose] public section

namespace Erdos160

open scoped BigOperators

variable {G : Type*} [CommGroup G]

/-- Bohr neighborhood for a finite set of complex multiplicative characters. -/
def bohr (Λ : Finset (G →* ℂ)) (r : ℝ) : Set G :=
  {x | ∀ γ ∈ Λ, ‖1 - γ x‖ ≤ r}

theorem bohr_one {Λ : Finset (G →* ℂ)} {r : ℝ}
    (hr : 0 ≤ r) : (1 : G) ∈ bohr Λ r := by
  intro γ _
  simpa only [map_one, sub_self, norm_zero] using hr

theorem bohr_mono_radius {Λ : Finset (G →* ℂ)} {r t : ℝ} (hrt : r ≤ t) :
    bohr Λ r ⊆ bohr Λ t :=
  fun _ hx γ hγ => (hx γ hγ).trans hrt

theorem bohr_mul {Λ : Finset (G →* ℂ)} {r t : ℝ}
    {x y : G} (hx : x ∈ bohr Λ r) (hy : y ∈ bohr Λ t)
    (hunit : ∀ γ ∈ Λ, ∀ z, ‖γ z‖ = 1) :
    x * y ∈ bohr Λ (r + t) := by
  intro γ hγ
  rw [map_mul]
  have hid : 1 - γ x * γ y = (1 - γ x) + γ x * (1 - γ y) := by ring
  rw [hid]
  calc
    ‖(1 - γ x) + γ x * (1 - γ y)‖ ≤ ‖1 - γ x‖ + ‖γ x * (1 - γ y)‖ :=
      norm_add_le _ _
    _ = ‖1 - γ x‖ + ‖1 - γ y‖ := by rw [norm_mul, hunit γ hγ x, one_mul]
    _ ≤ r + t := add_le_add (hx γ hγ) (hy γ hγ)

theorem bohr_inv {Λ : Finset (G →* ℂ)} {r : ℝ}
    {x : G} (hx : x ∈ bohr Λ r)
    (hunit : ∀ γ ∈ Λ, ∀ z, ‖γ z‖ = 1) :
    x⁻¹ ∈ bohr Λ r := by
  intro γ hγ
  have hid : 1 - γ (x⁻¹) = -(γ (x⁻¹) * (1 - γ x)) := by
    have hm : γ (x⁻¹) * γ x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rw [mul_sub, mul_one, hm, neg_sub]
  rw [hid, norm_neg, norm_mul, hunit γ hγ (x⁻¹), one_mul]
  exact hx γ hγ

/-- A translate by n pairwise-difference shifts grows the radii by at most 2*n*t. -/
theorem bohr_translate_pairs {Λ : Finset (G →* ℂ)} {r t : ℝ}
    {n : ℕ} {x : G} {a b : Fin n → G}
    (hx : x ∈ bohr Λ r)
    (ha : ∀ i, a i ∈ bohr Λ t) (hb : ∀ i, b i ∈ bohr Λ t)
    (hunit : ∀ γ ∈ Λ, ∀ z, ‖γ z‖ = 1) :
    x * (∏ i, a i * (b i)⁻¹) ∈ bohr Λ (r + 2 * (n : ℝ) * t) := by
  have hprod : ∀ s : Finset (Fin n),
      x * (∏ i ∈ s, a i * (b i)⁻¹) ∈ bohr Λ (r + 2 * (s.card : ℝ) * t) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hx
    | @insert j s hj ih =>
      have hj' := bohr_mul (ha j) (bohr_inv (hb j) hunit) hunit
      have hh := bohr_mul ih hj' hunit
      rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
      have hR : r + 2 * ((s.card : ℝ) + 1) * t = r + 2 * (s.card : ℝ) * t + (t+t) := by ring
      rw [hR]
      have hG : x * (a j * (b j)⁻¹ * ∏ i ∈ s, a i * (b i)⁻¹) =
          (x * ∏ i ∈ s, a i * (b i)⁻¹) * (a j * (b j)⁻¹) := by ac_rfl
      rw [hG]
      exact hh
  simpa using hprod Finset.univ

end Erdos160

#print axioms Erdos160.bohr_translate_pairs
