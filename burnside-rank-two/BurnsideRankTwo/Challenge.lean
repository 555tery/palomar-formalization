module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.GroupTheory.Index

@[expose] public section

namespace BurnsideRankTwo

abbrev FreeBurnside (n : ℕ) :=
  FreeGroup (Fin 2) ⧸ Subgroup.normalClosure
    (Set.range fun w : FreeGroup (Fin 2) => w ^ n)

abbrev MetabelianBurnside (n : ℕ) :=
  FreeBurnside n ⧸ Subgroup.derivedSeries (FreeBurnside n) 2

def orderExponent (p k : ℕ) : ℕ :=
  let n := p ^ k
  ((p - 1) * (k * n ^ 2 + 6 * k) - (n - 1) * (n + 2 * p)) /
    (2 * (p - 1))

theorem order_prime_power (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    Finite (MetabelianBurnside (p ^ k)) ∧
    Nat.card (MetabelianBurnside (p ^ k)) = p ^ orderExponent p k ∧
    2 * (p - 1) * orderExponent p k + (p ^ k - 1) * (p ^ k + 2 * p) =
      (p - 1) * (k * (p ^ k) ^ 2 + 6 * k) := by
  sorry

end BurnsideRankTwo
