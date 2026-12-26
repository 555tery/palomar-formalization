module

public import BurnsideRankTwo.SignedPeriodicCyclePullback
public import BurnsideRankTwo.PowerGridModulusBridge

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088
open ChainCoordinates

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

/-- The chain-level periodic map agrees with the coordinate pullback of a
lower Binary cycle, including its signed edge convention. -/
theorem signed_periodic_pullback_binary_array (p k : ℕ) [Fact p.Prime]
    (d : Edges (Binary.A (p^(k+1))) 2)
    (hd : d ∈ analyticCycleLattice (p^(k+1))) :
    binaryEdgeArray (p^(k+2))
      (signedPeriodicCyclePullback p k (binaryToGridCycle (p^(k+1)) d hd)) =
      gridEdgePullback (reducePlane p (k+1)) (binaryEdgeArray (p^(k+1)) d) := by
  simp [signedPeriodicCyclePullback, gridEdgeArrayEquiv, binaryToGridCycle]

#print axioms signed_periodic_pullback_binary_array

end BurnsideRankTwo
