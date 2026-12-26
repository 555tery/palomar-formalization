module

public import BurnsideRankTwo.SignedGraphRecurrence
public import BurnsideRankTwo.GridLowerBridge
public import BurnsideRankTwo.ScalarExponentSequence

@[expose] public section

namespace BurnsideRankTwo
open OMA.S_mo_485088 ChainCoordinates GridContraction

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

/-- Exactly the scalar and graph factors required by order_from_index_factors.
Only the two concrete periodic identities and injectivity of the concrete
pullback remain as hypotheses. -/
theorem signed_scalar_graph_factors_of_periodic
    (p k : ℕ) [Fact p.Prime] [NeZero p]
    [NeZero (p*(p^k))] [NeZero (p*(p*(p^k)))]
    (tau : (edgeBoundary (gridProjection (p*(p^k)))).ker →+
      Edges (Binary.A (p^(k+2))) 2)
    (htau : Function.Injective tau)
    (hperiodicCycle :
      analyticCycleLattice (p^(k+2)) ⊓ (signedPairGraphProjection p (k+1)).ker =
        (⊤ : AddSubgroup (edgeBoundary (gridProjection (p*(p^k)))).ker).map tau)
    (hperiodicRelation :
      analyticRelationLattice (p^(k+2)) ⊓ (signedPairGraphProjection p (k+1)).ker =
        (fineInducedRelations p (p^k)).map tau) :
    ∃ t g : ℕ,
      scalarIndex p (k+2) = p^t * (scalarIndex p k)^(p^2) ∧
      (analyticRelationLattice (p^(k+2))).relIndex (analyticCycleLattice (p^(k+2))) =
        p^g * (analyticRelationLattice (p^k)).relIndex (analyticCycleLattice (p^k)) *
          (scalarIndex p k)^(p^2-1) ∧
      2*t + (p+1)*(p^(k+1))^2 =
        (k+2)*((p^(k+1))^2*(p^2-1)) + 2*(p^(k+1))^2 ∧
      g+(p+1)*p^(k+1)=t+2 := by
  obtain ⟨t,g,hC,hex,hg⟩ := signed_graph_recurrence_of_periodic p k tau htau
    hperiodicCycle hperiodicRelation (gridLowerRelations_index_eq_analytic (p^k))
  obtain ⟨u,hA,hex'⟩ := scalar_index_factor p k
  have he : u=t := by omega
  subst u
  refine ⟨t,g,hA,?_,hex,hg⟩
  simpa only [scalarIndex,cyclicNormFamily,NormPlane] using hC

#print axioms signed_scalar_graph_factors_of_periodic
end BurnsideRankTwo
