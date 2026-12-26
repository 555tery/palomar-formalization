module

public import BurnsideRankTwo.SignedGraphNormCoverage
public import BurnsideRankTwo.PrimePeriodicGraph

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem prime_graph_defect_vanishes (p : ℕ) [Fact p.Prime]
    (e : Edges (Binary.A (p^(0+1))) 2)
    (he : e ∈ analyticCycleLattice (p^(0+1)))
    (hx : (binaryEdgeArray (p^(0+1)) e).1 ∈ weightedNormLattice (p^(0+1))
        (cyclicNormFamily (NormPlane p (0+1))))
    (hy : (binaryEdgeArray (p^(0+1)) e).2 ∈ weightedNormLattice (p^(0+1))
        (cyclicNormFamily (NormPlane p (0+1)))) :
    e ∈ analyticRelationLattice (p^(0+1)) := by
  classical
  have hζ := Complex.isPrimitiveRoot_exp (p^(0+1)) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  obtain ⟨r,hr,hproj⟩ := signed_graph_cycle_projection_of_full_norm p 0 hζ e he hx hy
  have hker : e-r ∈ (signedChartQProjection p 0).ker := by
    change signedChartQProjection p 0 (e-r)=0
    rw [map_sub,hproj,sub_self]
  have hmem := (analyticRelationLattice (p^(0+1))).add_mem
    (prime_projection_kernel_le_relation p hker) hr
  simpa using hmem

#print axioms prime_graph_defect_vanishes

end BurnsideRankTwo
