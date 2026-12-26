module

public import BurnsideRankTwo.InducedLiftClosure
public import BurnsideRankTwo.GridNormCycleSpecialized

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088 GridContraction ChainCoordinates

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem signed_induced_lower_lift_of_power_generators (p k : ℕ) [Fact p.Prime]
    (hpower : ∀ (t : Binary.A (p^(k+1))) (w : Words 2),
      gridEdgePullback (reducePlane p (k+1))
        (binaryEdgeArray (p^(k+1)) ((trace (Binary.P (p^(k+1))) (w^(p^(k+1)))).cost t)) ∈
        (analyticRelationLattice (p^(k+2))).map (binaryEdgeArray (p^(k+2))).toAddMonoidHom) :
    (signedInducedLower p k).map (signedPeriodicCyclePullback p k) ≤
      analyticRelationLattice (p^(k+2)) :=
  signed_induced_lower_lift_of_array_generators p k hpower
    (fun t g c hc => embedded_grid_norm_cycle_lift p k t g c hc)

#print axioms signed_induced_lower_lift_of_power_generators

end BurnsideRankTwo
