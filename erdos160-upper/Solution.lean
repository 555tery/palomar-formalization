module

public import E160Upper.FullProof
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# An upper bound for Erdős problem 160
-/

@[expose] public section

open Filter Real

namespace E160Upper

/-- For every sufficiently large positive integer N there is a colouring
of [1,N] with at most exp(C (log N)^(3/4) (log log N)^(1/4)) colours, for a
single absolute C > 0. Every four-term arithmetic progression in that
interval with positive step receives at least three distinct colours.
The values of the colouring outside the interval are immaterial.
This is an upper bound and does not determine the asymptotic order. -/
theorem erdos160_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∃ k : ℕ,
      (k : ℝ) ≤ exp (C * log (N:ℝ) ^ (3/4:ℝ) * log (log (N:ℝ)) ^ (1/4:ℝ)) ∧
      ∃ f : ℕ → Fin k, ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 3*d ≤ N →
        3 ≤ ({f a, f (a+d), f (a+2*d), f (a+3*d)} : Finset (Fin k)).card :=
  E160Upper.upper

end E160Upper

#print axioms E160Upper.erdos160_upper
