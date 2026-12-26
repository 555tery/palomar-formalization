module

public import BurnsideRankTwo.AnalyticPresentation
public import BurnsideRankTwo.RelativeGraphIndex
public import BurnsideRankTwo.GraphContractionIndices

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088 ChainCoordinates GridContraction

/-- Graph-index step from log55 equations (3) and (4). The hypotheses
are the exact periodic intersections, top projected index, and identification
of the lower grid index with the original analytic index. -/
theorem analytic_graph_index_factor
    (p l g : ℕ) (hp : 1 < p) [NeZero p] [NeZero l]
    [NeZero (p*l)] [NeZero (p*(p*l))]
    {B : Type*} [AddCommGroup B]
    (proj : Edges (Binary.A (p*(p*l))) 2 →+ B)
    (tau : (edgeBoundary (gridProjection (p*l))).ker →+
      Edges (Binary.A (p*(p*l)) ) 2)
    (htau : Function.Injective tau)
    (hperiodicCycle :
      analyticCycleLattice (p*(p*l)) ⊓ proj.ker =
        (⊤ : AddSubgroup (edgeBoundary (gridProjection (p*l))).ker).map tau)
    (hperiodicRelation :
      analyticRelationLattice (p*(p*l)) ⊓ proj.ker =
        (fineInducedRelations p l).map tau)
    (htop :
      ((analyticRelationLattice (p*(p*l))).map proj).relIndex
        ((analyticCycleLattice (p*(p*l))).map proj) = p^g)
    (hcoarse :
      (gridLowerRelations l).index =
        (analyticRelationLattice l).relIndex (analyticCycleLattice l)) :
    (analyticRelationLattice (p*(p*l))).relIndex
      (analyticCycleLattice (p*(p*l))) =
      p^g * (analyticRelationLattice l).relIndex (analyticCycleLattice l) *
        (weightedNormLattice l (Set.range (fun x : ZMod l × ZMod l =>
          AddSubgroup.zmultiples x))).index^(p^2-1) := by
  have hcontract := (graphContraction_indices p l hp).1
  have hker :
      (analyticRelationLattice (p*(p*l)) ⊓ proj.ker).relIndex
        (analyticCycleLattice (p*(p*l)) ⊓ proj.ker) =
      (fineInducedRelations p l).index := by
    rw [hperiodicRelation,hperiodicCycle,
      AddSubgroup.relIndex_map_map_of_injective _ _ htau,
      AddSubgroup.relIndex_top_right]
  rw [relative_projection_index proj _ _ (analyticRelationLattice_le _),
    htop,hker,hcontract,hcoarse]
  simp only [pow_two, mul_assoc]

#print axioms analytic_graph_index_factor

end BurnsideRankTwo
