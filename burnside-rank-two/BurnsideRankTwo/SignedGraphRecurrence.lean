module

public import BurnsideRankTwo.AnalyticGraphFactor
public import BurnsideRankTwo.SignedGraphTopFactor

@[expose] public section

namespace BurnsideRankTwo
open OMA.S_mo_485088 ChainCoordinates GridContraction

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem analytic_graph_index_factor_of_eq
    (p l g n : ℕ) (hp : 1 < p) [NeZero p] [NeZero l]
    [NeZero (p*l)] [NeZero (p*(p*l))] [NeZero n]
    (hn : n = p*(p*l))
    {B : Type*} [AddCommGroup B]
    (proj : Edges (Binary.A n) 2 →+ B)
    (tau : (edgeBoundary (gridProjection (p*l))).ker →+ Edges (Binary.A n) 2)
    (htau : Function.Injective tau)
    (hperiodicCycle : analyticCycleLattice n ⊓ proj.ker =
      (⊤ : AddSubgroup (edgeBoundary (gridProjection (p*l))).ker).map tau)
    (hperiodicRelation : analyticRelationLattice n ⊓ proj.ker =
      (fineInducedRelations p l).map tau)
    (htop : ((analyticRelationLattice n).map proj).relIndex
      ((analyticCycleLattice n).map proj) = p^g)
    (hcoarse : (gridLowerRelations l).index =
      (analyticRelationLattice l).relIndex (analyticCycleLattice l)) :
    (analyticRelationLattice n).relIndex (analyticCycleLattice n) =
      p^g * (analyticRelationLattice l).relIndex (analyticCycleLattice l) *
        (weightedNormLattice l (Set.range (fun x : ZMod l × ZMod l =>
          AddSubgroup.zmultiples x))).index^(p^2-1) := by
  subst n
  exact analytic_graph_index_factor p l g hp proj tau htau hperiodicCycle
    hperiodicRelation htop hcoarse

/-- Exact graph recurrence from the two periodic identifications. The top
factor and exponent relation are proved, rather than assumed. -/
theorem signed_graph_recurrence_of_periodic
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
        (fineInducedRelations p (p^k)).map tau)
    (hcoarse : (gridLowerRelations (p^k)).index =
      (analyticRelationLattice (p^k)).relIndex (analyticCycleLattice (p^k))) :
    ∃ t g : ℕ,
      (analyticRelationLattice (p^(k+2))).relIndex (analyticCycleLattice (p^(k+2))) =
        p^g * (analyticRelationLattice (p^k)).relIndex (analyticCycleLattice (p^k)) *
          (weightedNormLattice (p^k) (Set.range (fun x : ZMod (p^k) × ZMod (p^k) =>
            AddSubgroup.zmultiples x))).index^(p^2-1) ∧
      2*t + (p+1)*(p^(k+1))^2 =
        (k+2)*((p^(k+1))^2*(p^2-1)) + 2*(p^(k+1))^2 ∧
      g+(p+1)*p^(k+1)=t+2 := by
  obtain ⟨t,g,htop,hex,hg⟩ := signed_graph_top_factor p k
  have hn : p^(k+2)=p*(p*(p^k)) := by
    simp only [show k+2=(k+1)+1 by omega, pow_succ]
    ac_rfl
  refine ⟨t,g,?_,hex,hg⟩
  exact analytic_graph_index_factor_of_eq p (p^k) g (p^(k+2))
    (Fact.out : p.Prime).one_lt hn (signedPairGraphProjection p (k+1)) tau
    htau hperiodicCycle hperiodicRelation htop hcoarse

#print axioms signed_graph_recurrence_of_periodic
end BurnsideRankTwo
