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

/-- Pull back an integer array along a map of vertex sets. -/
def gridScalarPullback {A B : Type*} (π : A → B) : (B → ℤ) →+ (A → ℤ) where
  toFun f x := f (π x)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem grid_delta_pullback
    {A B : Type} [Fintype A] [DecidableEq B] (π : A → B) (a : B) :
    gridScalarPullback π (intPointDelta a) =
      ∑ b : A, if π b = a then intPointDelta b else 0 := by
  classical
  funext x
  rw [Finset.sum_apply, Finset.sum_eq_single x]
  · by_cases h : π x = a <;> simp [gridScalarPullback, intPointDelta, h]
  · intro b _ hb
    by_cases h : π b = a <;> simp [h, intPointDelta, Ne.symm hb]
  · simp

/-- Boundary of an elementary oriented face, in the signed array convention. -/
def gridCurl (n : ℕ) [NeZero n] :
    ((ZMod n × ZMod n) → ℤ) →+
      (((ZMod n × ZMod n) → ℤ) × ((ZMod n × ZMod n) → ℤ)) where
  toFun f := (gridIntShiftDiff n (0,1) f, -gridIntShiftDiff n (1,0) f)
  map_zero' := by simp
  map_add' f g := by simp [add_comm]

theorem gridCurl_pullback
    (n m : ℕ) [NeZero n] [NeZero m]
    (π : (ZMod n × ZMod n) →+ (ZMod m × ZMod m))
    (hx : π (1,0) = (1,0)) (hy : π (0,1) = (0,1))
    (f : (ZMod m × ZMod m) → ℤ) :
    gridEdgePullback π (gridCurl m f) =
      gridCurl n (gridScalarPullback π f) := by
  apply Prod.ext <;> funext x <;>
    simp [gridEdgePullback, gridScalarPullback, gridCurl, gridIntShiftDiff, map_add, hx, hy]

/-- The pullback of a lower elementary square is the sum of the upper
elementary squares over the fibre of its basepoint. -/
theorem grid_square_pullback
    (n m : ℕ) [NeZero n] [NeZero m]
    (π : (ZMod n × ZMod n) →+ (ZMod m × ZMod m))
    (hx : π (1,0) = (1,0)) (hy : π (0,1) = (0,1))
    (a : ZMod m × ZMod m) :
    gridEdgePullback π (gridCurl m (intPointDelta a)) =
      ∑ b : ZMod n × ZMod n, if π b = a then gridCurl n (intPointDelta b) else 0 := by
  classical
  rw [gridCurl_pullback n m π hx hy, grid_delta_pullback, map_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : π b = a <;> simp [h]

/-- An x-axis loop has constant x coefficient on one horizontal row. -/
def gridXAxis (n : ℕ) : (ZMod n → ℤ) →+
    (((ZMod n × ZMod n) → ℤ) × ((ZMod n × ZMod n) → ℤ)) where
  toFun f := (fun v => f v.2, 0)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A y-axis loop has constant y coefficient on one vertical column. -/
def gridYAxis (n : ℕ) : (ZMod n → ℤ) →+
    (((ZMod n × ZMod n) → ℤ) × ((ZMod n × ZMod n) → ℤ)) where
  toFun f := (0, fun v => f v.1)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem grid_xaxis_pullback (n m : ℕ) [NeZero n] (ρ : ZMod n → ZMod m) (a : ZMod m) :
    gridEdgePullback (fun v => (ρ v.1, ρ v.2)) (gridXAxis m (intPointDelta a)) =
      ∑ b : ZMod n, if ρ b = a then gridXAxis n (intPointDelta b) else 0 := by
  classical
  have h (f : ZMod m → ℤ) :
      gridEdgePullback (fun v => (ρ v.1, ρ v.2)) (gridXAxis m f) =
        gridXAxis n (gridScalarPullback ρ f) := rfl
  rw [h, grid_delta_pullback, map_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : ρ b = a <;> simp [hb]

theorem grid_yaxis_pullback (n m : ℕ) [NeZero n] (ρ : ZMod n → ZMod m) (a : ZMod m) :
    gridEdgePullback (fun v => (ρ v.1, ρ v.2)) (gridYAxis m (intPointDelta a)) =
      ∑ b : ZMod n, if ρ b = a then gridYAxis n (intPointDelta b) else 0 := by
  classical
  have h (f : ZMod m → ℤ) :
      gridEdgePullback (fun v => (ρ v.1, ρ v.2)) (gridYAxis m f) =
        gridYAxis n (gridScalarPullback ρ f) := rfl
  rw [h, grid_delta_pullback, map_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : ρ b = a <;> simp [hb]

#print axioms grid_xaxis_pullback
#print axioms grid_yaxis_pullback

#print axioms grid_square_pullback

#print axioms grid_cycle_pullback
#print axioms periodic_pullback_norm_sum
#print axioms norm_sum_multiple_of_order

end BurnsideRankTwo
