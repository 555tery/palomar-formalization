module

public import BurnsideRankTwo.CoefficientArrayNorm
public import BurnsideRankTwo.GridArrayBoundary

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

/-- Coordinatewise pullback of the two signed edge arrays. -/
def gridEdgePullback {A B : Type*} (π : A → B) :
    ((B → ℤ) × (B → ℤ)) →+ ((A → ℤ) × (A → ℤ)) where
  toFun f := (fun x => f.1 (π x), fun x => f.2 (π x))
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A grid cover whose coordinate shifts descend to the corresponding shifts
commutes with the signed edge boundary. -/
theorem grid_boundary_pullback
    (n m : ℕ) [NeZero n] [NeZero m]
    (π : (ZMod n × ZMod n) →+ (ZMod m × ZMod m))
    (hx : π (1,0) = (1,0)) (hy : π (0,1) = (0,1))
    (f : ((ZMod m × ZMod m) → ℤ) × ((ZMod m × ZMod m) → ℤ)) :
    gridIntBoundary n (gridEdgePullback π f) =
      fun x => gridIntBoundary m f (π x) := by
  funext x
  simp [gridIntBoundary, gridIntShiftDiff, gridEdgePullback, map_add, hx, hy]

/-- A pulled-back lower cycle is an upper cycle. This does not by itself
assert that the upper cycle is a Burnside relation. -/
theorem grid_cycle_pullback
    (n m : ℕ) [NeZero n] [NeZero m]
    (π : (ZMod n × ZMod n) →+ (ZMod m × ZMod m))
    (hx : π (1,0) = (1,0)) (hy : π (0,1) = (0,1))
    (f : ((ZMod m × ZMod m) → ℤ) × ((ZMod m × ZMod m) → ℤ))
    (hf : f ∈ (gridIntBoundary m).ker) :
    gridEdgePullback π f ∈ (gridIntBoundary n).ker := by
  change gridIntBoundary n (gridEdgePullback π f) = 0
  rw [grid_boundary_pullback n m π hx hy]
  have h : gridIntBoundary m f = 0 := hf
  rw [h]
  rfl

#print axioms grid_cycle_pullback
#print axioms periodic_pullback_norm_sum
#print axioms norm_sum_multiple_of_order

end BurnsideRankTwo
