module

public import Mathlib

public section

/-!
# Historical two-band improvement of the Behrend bound

For every real C strictly greater than 2√ln(250/73), all sufficiently
large N admit a subset of {1,…,N} with no nontrivial three-term arithmetic
progression and size at least N exp(-C√ln N). Logarithms here are natural.
This gives the base-2 Behrend constant at most 2√log₂(250/73).
It is a historical improvement, not a current record or a solution of Erdős #142.
-/

/-- The complete eventual lower bound on three-term-progression-free set sizes. -/
theorem BehrendCertificate.main_result :
    ∀ C : ℝ, 2 * Real.sqrt (Real.log (250 / 73)) < C →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
          (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = y + y → x = z) ∧
          (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ))) ≤ (A.card : ℝ) := by
  sorry
