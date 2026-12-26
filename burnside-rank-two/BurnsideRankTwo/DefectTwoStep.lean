module

public import BurnsideRankTwo.SimultaneousConcrete
public import BurnsideRankTwo.SignedDefectBase

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088 GridContraction ChainCoordinates

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p*p^k) :=
  ⟨mul_ne_zero (Fact.out : p.Prime).ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)⟩

/-- Defect zero for the concrete rank-two graph at exponent p^k. -/
def signedDefectVanishes (p k : ℕ) [Fact p.Prime] : Prop :=
  ∀ e : Edges (Binary.A (p^k)) 2, e ∈ analyticCycleLattice (p^k) →
    (binaryEdgeArray (p^k) e).1 ∈ weightedNormLattice (p^k)
      (cyclicNormFamily (NormPlane p k)) →
    (binaryEdgeArray (p^k) e).2 ∈ weightedNormLattice (p^k)
      (cyclicNormFamily (NormPlane p k)) →
    e ∈ analyticRelationLattice (p^k)

/-- Base cases and the concrete two-step induction. The only unresolved
inputs in this formulation are the stated periodic lift and kernel inclusion. -/
theorem signed_two_step_defect_induction (p : ℕ) [Fact p.Prime]
    (hlift : ∀ k,
      (signedInducedLower p k).map (signedPeriodicCyclePullback p k) ≤
        analyticRelationLattice (p^(k+2)))
    (hperiodic : ∀ k,
      (⊤ : AddSubgroup (edgeBoundary (gridProjection (p^(k+1)))).ker).map
        (signedPeriodicCyclePullback p k) ≤ (signedChartQProjection p (k+1)).ker) :
    (∀ k, signedDefectVanishes p k) ∧
    (∀ k,
      analyticRelationLattice (p^(k+2)) ⊓
        (⊤ : AddSubgroup (edgeBoundary (gridProjection (p^(k+1)))).ker).map
          (signedPeriodicCyclePullback p k) =
        (signedInducedLower p k).map (signedPeriodicCyclePullback p k)) := by
  have h0 : signedDefectVanishes p 0 := by
    intro e he _ _
    exact exponent_zero_graph_defect_vanishes p e he
  have h1 : signedDefectVanishes p 1 := by
    intro e he hx hy
    apply (prime_actual_signedFullNormCycles_eq p).ge
    exact ⟨he,hx,hy⟩
  have hcoarse (k : ℕ) (hk : signedDefectVanishes p k) :
      coarseIntersection (p^k) ≤ gridLowerRelations (p^k) := by
    apply coarseIntersection_le_gridLowerRelations_of_binary_defect
    exact hk
  have hstep : ∀ k, signedDefectVanishes p k → signedDefectVanishes p (k+2) := by
    intro k hk e he hx hy
    have h := signed_simultaneous_step p k (hcoarse k hk) (hlift k) (hperiodic k)
    apply h.1.ge
    exact ⟨he,hx,hy⟩
  have hall := two_step_defect_vanishing (fun k => signedDefectVanishes p k) h0 h1 hstep
  refine ⟨hall,?_⟩
  intro k
  exact (signed_simultaneous_step p k (hcoarse k (hall k)) (hlift k) (hperiodic k)).2

#print axioms signed_two_step_defect_induction

end BurnsideRankTwo
