module

public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quantitative Roth and Erdős Problem 160
-/

@[expose] public section

open Filter Real

namespace PalomarRoth

 /-- For all sufficiently large N, a subset of {1,…,N} with no nonconstant three-term arithmetic progression has cardinality at most N exp(−c (log N)^(2/11)), for an absolute c>0.-/
theorem quantitative_roth :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N → ThreeAPFree (A : Set ℕ) →
      (A.card : ℝ) ≤ N * exp (-(c * log (N : ℝ) ^ ((2 : ℝ)/11))) :=
  by sorry

 /-- For all sufficiently large N, any k-colouring of {1,…,N} assigning at least three colours to every positive-step four-term progression needs k ≥ exp(c (log N)^(2/11)) for an absolute c>0. This is a lower bound, not an asymptotic formula.-/
theorem erdos160_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, ∀ f : ℕ → Fin k,
      (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 3*d ≤ N →
        3 ≤ ({f a, f (a+d), f (a+2*d), f (a+3*d)} : Finset (Fin k)).card) →
      exp (c * log (N : ℝ) ^ ((2 : ℝ)/11)) ≤ (k : ℝ) :=
  by sorry

end PalomarRoth
