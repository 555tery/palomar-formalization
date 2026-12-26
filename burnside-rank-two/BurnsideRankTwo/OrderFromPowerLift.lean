module

public import BurnsideRankTwo.OrderFromPeriodicRelation
public import BurnsideRankTwo.DefectInductionFromLift
public import BurnsideRankTwo.InducedLiftSpecialized

@[expose] public section

namespace BurnsideRankTwo
open OMA.S_mo_485088 GridContraction ChainCoordinates

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

/-- Original rank-two order, conditional solely on lifting the actual lower
power generators. All norm generators, periodic intersections and index
factors are already established in the imported modules. -/
theorem order_from_periodic_power_lift
    (p : ℕ) [Fact p.Prime]
    (hpower : ∀ j (t : Binary.A (p^(j+1))) (w : Words 2),
      gridEdgePullback (reducePlane p (j+1))
        (binaryEdgeArray (p^(j+1))
          ((trace (Binary.P (p^(j+1))) (w^(p^(j+1)))).cost t)) ∈
      (analyticRelationLattice (p^(j+2))).map
        (binaryEdgeArray (p^(j+2))).toAddMonoidHom)
    (k : ℕ) :
    Finite (H 2 (p^k) 2) ∧ Nat.card (H 2 (p^k) 2) = p^closedExponent p k ∧
      2*(p-1)*closedExponent p k + (p^k-1)*(p^k+2*p) =
        (p-1)*(k*(p^k)^2+6*k) := by
  have hlift : ∀ j,
      (signedInducedLower p j).map (signedPeriodicCyclePullback p j) ≤
        analyticRelationLattice (p^(j+2)) := by
    intro j
    exact signed_induced_lower_lift_of_power_generators p j (hpower j)
  have hind := signed_two_step_from_lift p hlift
  apply order_from_periodic_relation p ?_ k
  intro j
  let S := analyticRelationLattice (p^(j+2))
  let L := analyticCycleLattice (p^(j+2))
  let K := (signedPairGraphProjection p (j+1)).ker
  have hmeet : S ⊓ K = S ⊓ (L ⊓ K) := by
    apply le_antisymm
    · intro x hx
      exact ⟨hx.1,analyticRelationLattice_le _ hx.1,hx.2⟩
    · intro x hx
      exact ⟨hx.1,hx.2.2⟩
  have hF : signedInducedLower p j =
      (fineInducedRelations p (p^j)).map
        (gridCycleCast (pow_succ' p j)).symm.toAddMonoidHom := by
    ext z
    constructor
    · intro hz
      refine ⟨gridCycleCast (pow_succ' p j) z,hz,?_⟩
      simp
    · rintro ⟨y,hy,rfl⟩
      change gridCycleCast (pow_succ' p j)
        ((gridCycleCast (pow_succ' p j)).symm y) ∈ fineInducedRelations p (p^j)
      simpa using hy
  change S ⊓ K = _
  rw [hmeet]
  change S ⊓ (analyticCycleLattice (p^(j+2)) ⊓
    (signedPairGraphProjection p (j+1)).ker) = _
  rw [signedPeriodicCyclePullback_range]
  change analyticRelationLattice (p^(j+2)) ⊓ _ = _
  rw [(hind.2 j),hF]

#print axioms order_from_periodic_power_lift
end BurnsideRankTwo
