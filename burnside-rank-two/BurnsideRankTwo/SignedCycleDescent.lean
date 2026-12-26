module

public import BurnsideRankTwo.DefectArrayTransfer
public import BurnsideRankTwo.PeriodicLiftNorm

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

/-- Exact scalar transfer plus boundary naturality: a periodic norm-valued
upper cycle descends to a lower cycle with the induced coefficient norms. -/
theorem signed_norm_cycle_descends (p k : ℕ) [Fact p.Prime]
    (e : Edges (Binary.A (p^(k+2))) 2)
    (he : e ∈ analyticCycleLattice (p^(k+2)))
    (hz : signedChartQProjection p (k+1) e = 0)
    (hx : (binaryEdgeArray (p^(k+2)) e).1 ∈
      weightedNormLattice (p^(k+2)) (cyclicNormFamily (NormPlane p (k+2))))
    (hy : (binaryEdgeArray (p^(k+2)) e).2 ∈
      weightedNormLattice (p^(k+2)) (cyclicNormFamily (NormPlane p (k+2)))) :
    ∃ x y,
      x ∈ weightedNormLattice (p^k) (inflatedCyclicFamily p k Fact.out) ∧
      y ∈ weightedNormLattice (p^k) (inflatedCyclicFamily p k Fact.out) ∧
      (x,y) ∈ (gridIntBoundary (p^(k+1))).ker ∧
      gridEdgePullback (reducePlane p (k+1)) (x,y) = binaryEdgeArray (p^(k+2)) e := by
  obtain ⟨x,y,hx',hy',hxe,hye⟩ := signed_norm_arrays_descend p k e hz hx hy
  have hpull : gridEdgePullback (reducePlane p (k+1)) (x,y) =
      binaryEdgeArray (p^(k+2)) e := by
    apply Prod.ext
    · exact hxe
    · exact hye
  have hupper : gridEdgePullback (reducePlane p (k+1)) (x,y) ∈
      (gridIntBoundary (p^(k+2))).ker := by
    rw [hpull]
    change gridIntBoundary (p^(k+2)) (binaryEdgeArray (p^(k+2)) e) = 0
    rw [← grid_edgeBoundary_transport, show edgeBoundary (Binary.P (p^(k+2))) e=0 from he,
      map_zero]
  have hlower := (reducePlane_cycle_pullback_iff p (k+1) (x,y)).mp hupper
  exact ⟨x,y,hx',hy',hlower,hpull⟩

#print axioms signed_norm_cycle_descends

end BurnsideRankTwo
