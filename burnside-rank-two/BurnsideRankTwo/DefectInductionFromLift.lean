module

public import BurnsideRankTwo.DefectTwoStep
public import BurnsideRankTwo.SignedPeriodicCycleImage

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088 GridContraction ChainCoordinates

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p*p^k) :=
  ⟨mul_ne_zero (Fact.out : p.Prime).ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)⟩

/-- The exact signed cycle image supplies periodicity. The sole remaining
hypothesis is the concrete lift of induced lower relations to upper relations. -/
theorem signed_two_step_from_lift (p : ℕ) [Fact p.Prime]
    (hlift : ∀ k,
      (signedInducedLower p k).map (signedPeriodicCyclePullback p k) ≤
        analyticRelationLattice (p^(k+2))) :
    (∀ k, signedDefectVanishes p k) ∧
    (∀ k,
      analyticRelationLattice (p^(k+2)) ⊓
        (⊤ : AddSubgroup (edgeBoundary (gridProjection (p^(k+1)))).ker).map
          (signedPeriodicCyclePullback p k) =
        (signedInducedLower p k).map (signedPeriodicCyclePullback p k)) := by
  apply signed_two_step_defect_induction p hlift
  intro k
  rw [← signedPeriodicCyclePullback_range p k, signedPairGraphProjection_ker]
  exact inf_le_right

#print axioms signed_two_step_from_lift

end BurnsideRankTwo
