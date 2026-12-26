module

public import BurnsideRankTwo.ActualInducedDescent
public import BurnsideRankTwo.TauBinaryBridge

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088 GridContraction ChainCoordinates

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p*p^k) :=
  ⟨mul_ne_zero (Fact.out : p.Prime).ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)⟩

/-- F_(m,1), expressed on actual lower grid cycles. -/
noncomputable def signedInducedLower (p k : ℕ) [Fact p.Prime] :
    AddSubgroup (edgeBoundary (gridProjection (p^(k+1)))).ker :=
  (fineInducedRelations p (p^k)).comap
    (gridCycleCast (pow_succ' p k)).toAddMonoidHom

/-- Exact periodic descent into the concrete induced lower relation lattice. -/
theorem signed_norm_cycle_kernel_descends (p k : ℕ) [Fact p.Prime]
    (hcoarse : coarseIntersection (p^k) ≤ gridLowerRelations (p^k)) :
    signedFullNormCycles p (k+1) ⊓ (signedChartQProjection p (k+1)).ker ≤
      (signedInducedLower p k).map (signedPeriodicCyclePullback p k) := by
  intro e he
  obtain ⟨d,hd,hr,hpull⟩ := signed_periodic_cycle_descends_to_induced_relation p k e
    he.1.1 he.2 he.1.2.1 he.1.2.2 hcoarse
  let z := binaryToGridCycle (p^(k+1)) d hd
  refine ⟨z,?_,?_⟩
  · exact hr
  · apply (binaryEdgeArray (p^(k+2))).injective
    rw [signed_periodic_pullback_binary_array]
    exact hpull

/-- Actual log55 induction step. Top saturation, coefficient transfer and
the lower graph contraction are discharged by the preceding lemmas.
The remaining hypotheses are the intended relation-lift inclusion and the
fact that lower periodic cycles have zero top projection. -/
theorem signed_simultaneous_step (p k : ℕ) [Fact p.Prime]
    (hcoarse : coarseIntersection (p^k) ≤ gridLowerRelations (p^k))
    (hlift : (signedInducedLower p k).map (signedPeriodicCyclePullback p k) ≤
      analyticRelationLattice (p^(k+2)))
    (hperiodic :
      (⊤ : AddSubgroup (edgeBoundary (gridProjection (p^(k+1)))).ker).map
        (signedPeriodicCyclePullback p k) ≤ (signedChartQProjection p (k+1)).ker) :
    analyticRelationLattice (p^(k+2)) = signedFullNormCycles p (k+1) ∧
      analyticRelationLattice (p^(k+2)) ⊓
        (⊤ : AddSubgroup (edgeBoundary (gridProjection (p^(k+1)))).ker).map
          (signedPeriodicCyclePullback p k) =
        (signedInducedLower p k).map (signedPeriodicCyclePullback p k) := by
  apply signed_defect_step p (k+1) (signedPeriodicCyclePullback p k)
    ((⊤ : AddSubgroup (edgeBoundary (gridProjection (p^(k+1)))).ker).map
      (signedPeriodicCyclePullback p k))
    (signedInducedLower p k) (signedInducedLower p k)
    (signed_full_norm_relations_le p (k+1))
    (signed_norm_cycle_kernel_descends p k hcoarse) le_rfl hlift hperiodic
  exact AddSubgroup.map_mono le_top

#print axioms signed_norm_cycle_kernel_descends
#print axioms signed_simultaneous_step

end BurnsideRankTwo
