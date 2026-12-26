module

public import BurnsideRankTwo.SignedPeriodicCyclePullback

@[expose] public section
namespace BurnsideRankTwo
open OMA.S_mo_485088 GridContraction

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem gridEdgeArrayEquiv_cycle (n : ℕ) [NeZero n] (z : Edges (Grid n) 2) :
    z ∈ (edgeBoundary (gridProjection n)).ker ↔
      gridEdgeArrayEquiv n z ∈ (gridIntBoundary n).ker := by
  constructor
  · intro hz
    rw [← binary_analyticCycleLattice_map_grid] at hz
    obtain ⟨e,he,rfl⟩ := hz
    rw [← grid_cycleLattice_transport]
    refine ⟨e,he,?_⟩
    simp [gridEdgeArrayEquiv]
  · intro hz
    rw [← grid_cycleLattice_transport] at hz
    obtain ⟨e,he,heq⟩ := hz
    rw [← binary_analyticCycleLattice_map_grid]
    refine ⟨e,he,?_⟩
    apply (gridEdgeArrayEquiv n).injective
    rw [← heq]
    simp [gridEdgeArrayEquiv]

theorem analytic_cycle_iff_array (n : ℕ) [NeZero n] (e : Edges (Binary.A n) 2) :
    e ∈ analyticCycleLattice n ↔ binaryEdgeArray n e ∈ (gridIntBoundary n).ker := by
  constructor
  · intro h
    rw [← grid_cycleLattice_transport]
    exact ⟨e,h,rfl⟩
  · intro h
    rw [← grid_cycleLattice_transport] at h
    obtain ⟨e',he',he⟩ := h
    have heq : e'=e := (binaryEdgeArray n).injective he
    simpa [heq] using he'

theorem signed_pair_array_ker (p k : ℕ) [Fact p.Prime] :
    (pairedProjection (signedScalarQProjection p k)).ker =
      (gridEdgePullback (reducePlane p k)).range := by
  change (pairedProjection (signedScalarQProjection p k)).ker =
    (pairedProjection (periodicPullback (V := ℤ) (reducePlane p k))).range
  have hper : (periodicPullback (V := ℤ) (reducePlane p k)).range =
      periodicFunctions (reducePlane p k) :=
    pullback_range (reducePlane p k) (reducePlane_surjective p k)
  rw [pairedProjection_ker,signedScalarQProjection_ker,pairedProjection_range,hper]

/-- The actual upper cycle lattice intersects the periodic kernel precisely
in the image of the concrete injective lower-cycle pullback. -/
theorem signedPeriodicCyclePullback_range (p k : ℕ) [Fact p.Prime] :
    analyticCycleLattice (p^(k+2)) ⊓ (signedPairGraphProjection p (k+1)).ker =
      (⊤ : AddSubgroup (edgeBoundary (gridProjection (p^(k+1)))).ker).map
        (signedPeriodicCyclePullback p k) := by
  ext e
  constructor
  · intro he
    have hk : binaryEdgeArray (p^(k+2)) e ∈
        (pairedProjection (signedScalarQProjection p (k+1))).ker := by
      change (pairedProjection (signedScalarQProjection p (k+1)))
        (binaryEdgeArray (p^(k+2)) e)=0
      exact he.2
    rw [signed_pair_array_ker] at hk
    obtain ⟨f,hf⟩ := hk
    have hc := (analytic_cycle_iff_array (p^(k+2)) e).mp he.1
    rw [← hf] at hc
    have hfc := (reducePlane_cycle_pullback_iff p (k+1) f).mp hc
    let z := (gridEdgeArrayEquiv (p^(k+1))).symm f
    have hz : z ∈ (edgeBoundary (gridProjection (p^(k+1)))).ker := by
      apply (gridEdgeArrayEquiv_cycle _ _).mpr
      simpa [z] using hfc
    refine ⟨⟨z,hz⟩,trivial,?_⟩
    apply (binaryEdgeArray (p^(k+2))).injective
    simpa [signedPeriodicCyclePullback,z] using hf
  · rintro ⟨z,_,rfl⟩
    have hz := (gridEdgeArrayEquiv_cycle (p^(k+1)) z.val).mp z.property
    have hpull := (reducePlane_cycle_pullback_iff p (k+1)
      (gridEdgeArrayEquiv (p^(k+1)) z.val)).mpr hz
    constructor
    · apply (analytic_cycle_iff_array (p^(k+2)) _).mpr
      simpa [signedPeriodicCyclePullback] using hpull
    · change (pairedProjection (signedScalarQProjection p (k+1)))
        (binaryEdgeArray (p^(k+2)) (signedPeriodicCyclePullback p k z))=0
      have hk : binaryEdgeArray (p^(k+2)) (signedPeriodicCyclePullback p k z) ∈
          (gridEdgePullback (reducePlane p (k+1))).range := by
        refine ⟨gridEdgeArrayEquiv (p^(k+1)) z.val,?_⟩
        simp [signedPeriodicCyclePullback]
      rw [← signed_pair_array_ker] at hk
      exact hk

#print axioms signedPeriodicCyclePullback_range
end BurnsideRankTwo
