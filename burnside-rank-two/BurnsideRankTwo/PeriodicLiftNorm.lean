module

public import BurnsideRankTwo.CoefficientArrayNorm

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

/-- Pullback commutes with translation sums along an actual additive map.
This is an equality of coefficient arrays, not an assertion about cycles. -/
theorem periodic_pullback_norm_sum
    {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (π : A →+ B) (f : B → ℤ) (t g x : A) (n : ℕ) :
    (∑ j ∈ Finset.range n, f (π (x + t + j • g))) =
      ∑ j ∈ Finset.range n, f (π x + π t + j • π g) := by
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_add, map_nsmul]

/-- A norm taken over several complete periods is the corresponding integer
multiple of a single-period norm. -/
theorem norm_sum_multiple_of_order
    {A : Type*} [AddCommGroup A]
    (f : A → ℤ) (x g : A) (d q : ℕ) (hd : d • g = 0) :
    (∑ j ∈ Finset.range (d*q), f (x + j • g)) =
      q • (∑ j ∈ Finset.range d, f (x + j • g)) := by
  apply sum_range_periodic_mul
  intro j
  rw [add_nsmul, hd, zero_add]

#print axioms periodic_pullback_norm_sum
#print axioms norm_sum_multiple_of_order

end BurnsideRankTwo
