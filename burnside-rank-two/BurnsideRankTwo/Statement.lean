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

end BurnsideRankTwo
