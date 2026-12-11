module

public import Mathlib

public section

/-!
# Draft C-09: the unrestricted prime plateau has order p / ln p.

The witness j is exactly the first offset above p(p-1) at which
the largest p-term-progression-free subset exceeds (p-1)^2.
The minimality condition also includes offset zero.
This is the full extremal problem, not an ansatz-restricted variant.

The two-sided bound implies the asymptotic lower coefficient is at
least 1/800 and the upper coefficient is finite. It does not assert
that the coefficients agree, or give a sharp numerical upper bound.

Challenge only: the deliberate sorry is not evidence of a proof.
The corresponding Solution is pending source permission and replay.
-/

namespace PrimePlateauCertificate

/-- The interval [1, p(p-1)+j] contains a p-term-AP-free subset
strictly larger than (p-1)^2. Only progressions with positive step count. -/
@[expose] def BreaksPlateau (p j : ℕ) : Prop :=
  ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (p * (p - 1) + j) ∧
    (∀ a d : ℕ, 0 < d → ¬ (∀ i : ℕ, i < p → a + i * d ∈ A)) ∧
    (p - 1)^2 < A.card

end PrimePlateauCertificate

/-- Uniform two-sided bounds with an explicit positive lower coefficient. -/
theorem PrimePlateauCertificate.main_result :
    ∃ C P : ℕ, 1 ≤ C ∧ ∀ p ≥ P, p.Prime →
      ∃ j : ℕ, 1 ≤ j ∧
        PrimePlateauCertificate.BreaksPlateau p j ∧
        (∀ i : ℕ, i < j → ¬ PrimePlateauCertificate.BreaksPlateau p i) ∧
        (p : ℝ) < 800 * (j : ℝ) * Real.log p ∧
        (j : ℝ) * Real.log p ≤ (C : ℝ) * p := by
  sorry
