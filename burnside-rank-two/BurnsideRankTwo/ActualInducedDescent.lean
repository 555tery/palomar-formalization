module

public import BurnsideRankTwo.SignedCycleDescent
public import BurnsideRankTwo.SignedDefectAssembly
public import BurnsideRankTwo.ContractionDefect
public import BurnsideRankTwo.PowerGridModulusBridge

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088
open ChainCoordinates

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem signed_full_norm_relations_le (p k : ℕ) [Fact p.Prime] :
    analyticRelationLattice (p^(k+1)) ≤ signedFullNormCycles p k := by
  intro e he
  exact analyticRelationLattice_mem_binary_full_norm (p^(k+1)) e he

/-- The periodic residual of an upper norm-valued cycle descends to an
actual lower Binary cycle. If the lower defect vanishes, its grid image is
an induced relation, exactly as in log55 §3(4). -/
theorem signed_periodic_cycle_descends_to_induced_relation (p k : ℕ) [Fact p.Prime]
    (e : Edges (Binary.A (p^(k+2))) 2)
    (he : e ∈ analyticCycleLattice (p^(k+2)))
    (hz : signedChartQProjection p (k+1) e = 0)
    (hx : (binaryEdgeArray (p^(k+2)) e).1 ∈
      weightedNormLattice (p^(k+2)) (cyclicNormFamily (NormPlane p (k+2))))
    (hy : (binaryEdgeArray (p^(k+2)) e).2 ∈
      weightedNormLattice (p^(k+2)) (cyclicNormFamily (NormPlane p (k+2))))
    (hcoarse : coarseIntersection (p^k) ≤ gridLowerRelations (p^k)) :
    ∃ d : Edges (Binary.A (p^(k+1))) 2,
      ∃ hd : d ∈ analyticCycleLattice (p^(k+1)),
        gridCycleCast (pow_succ' p k) (binaryToGridCycle (p^(k+1)) d hd) ∈
          fineInducedRelations p (p^k) ∧
        gridEdgePullback (reducePlane p (k+1)) (binaryEdgeArray (p^(k+1)) d) =
          binaryEdgeArray (p^(k+2)) e := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  letI : NeZero (p * p^k) :=
    ⟨mul_ne_zero (Fact.out : p.Prime).ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)⟩
  obtain ⟨x,y,hx',hy',hker,hpull⟩ := signed_norm_cycle_descends p k e he hz hx hy
  have hm : (x,y) ∈ (analyticCycleLattice (p^(k+1))).map
      (binaryEdgeArray (p^(k+1))).toAddMonoidHom := by
    rw [grid_cycleLattice_transport]
    exact hker
  obtain ⟨d,hd,hda⟩ := hm
  change binaryEdgeArray (p^(k+1)) d = (x,y) at hda
  have hdx : (binaryEdgeArray (p^(k+1)) d).1 ∈
      weightedNormLattice (p^k) (inflatedCyclicFamily p k Fact.out) := by
    rw [hda]
    exact hx'
  have hdy : (binaryEdgeArray (p^(k+1)) d).2 ∈
      weightedNormLattice (p^k) (inflatedCyclicFamily p k Fact.out) := by
    rw [hda]
    exact hy'
  have hmem := binary_cycle_inflated_induced p k d hd hdx hdy
  have hr := induced_defect_le_of_lower p (p^k) (Fact.out : p.Prime).one_lt hcoarse hmem
  refine ⟨d,hd,hr,?_⟩
  rw [hda]
  exact hpull

#print axioms signed_full_norm_relations_le
#print axioms signed_periodic_cycle_descends_to_induced_relation

end BurnsideRankTwo
