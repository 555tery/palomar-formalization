module

public import BurnsideRankTwo.SignedProjectionKernel
public import BurnsideRankTwo.GraphSaturationArrayBridge
public import BurnsideRankTwo.AxisCycles
public import BurnsideRankTwo.GridConstantArray
public import BurnsideRankTwo.RelativeGraphIndex

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem signedChartQProjection_zero_iff (p k : ℕ) [Fact p.Prime]
    (e : Edges (Binary.A (p^(k+1))) 2) :
    signedChartQProjection p k e=0 ↔
      (binaryEdgeArray (p^(k+1)) e).1 ∈ periodicFunctions (reducePlane p k) ∧
      (binaryEdgeArray (p^(k+1)) e).2 ∈ periodicFunctions (reducePlane p k) := by
  simp only [← signedScalarQProjection_ker p k]
  constructor
  · intro h
    constructor
    · change signedScalarQProjection p k (binaryEdgeArray (p^(k+1)) e).1=0
      funext i
      have hh := congrFun h i
      rw [signedChartQProjection_binaryEdgeArray] at hh
      exact congrArg Prod.fst hh
    · change signedScalarQProjection p k (binaryEdgeArray (p^(k+1)) e).2=0
      funext i
      have hh := congrFun h i
      rw [signedChartQProjection_binaryEdgeArray] at hh
      exact congrArg Prod.snd hh
  · rintro ⟨hx,hy⟩
    funext i
    rw [signedChartQProjection_binaryEdgeArray]
    apply Prod.ext
    · exact congrFun (show signedScalarQProjection p k (binaryEdgeArray (p^(k+1)) e).1=0 from hx) i
    · exact congrFun (show signedScalarQProjection p k (binaryEdgeArray (p^(k+1)) e).2=0 from hy) i

theorem prime_periodic_array_constant (p : ℕ) [Fact p.Prime]
    (f : (ZMod (p^(0+1)) × ZMod (p^(0+1))) → ℤ)
    (hf : f ∈ periodicFunctions (reducePlane p 0)) :
    f = f 0 • 1 := by
  funext v
  have he : reducePlane p 0 v = reducePlane p 0 0 :=
    @Subsingleton.elim (ZMod 1 × ZMod 1) inferInstance _ _
  rw [equal_on_fibers (reducePlane p 0) f hf v 0 he]
  simp

theorem prime_projection_kernel_le_relation (p : ℕ) [Fact p.Prime] :
    (signedChartQProjection p 0).ker ≤ analyticRelationLattice (p^(0+1)) := by
  intro e he
  obtain ⟨hx,hy⟩ := (signedChartQProjection_zero_iff p 0 e).mp he
  let n := p^(0+1)
  let a := (binaryEdgeArray n e).1 0
  let b := (binaryEdgeArray n e).2 0
  have hx' : (binaryEdgeArray n e).1 = a • 1 := prime_periodic_array_constant p _ hx
  have hy' : (binaryEdgeArray n e).2 = b • 1 := prime_periodic_array_constant p _ hy
  have hax : binaryEdgeArray n (axisTotal n 0)=(1,0) := by
    exact grid_all_x_array n
  have hay : binaryEdgeArray n (axisTotal n 1)=(0,1) := by
    exact grid_all_y_array n
  have heq : e = a • axisTotal n 0 + b • axisTotal n 1 := by
    apply (binaryEdgeArray n).injective
    rw [map_add,map_zsmul,map_zsmul,hax,hay]
    apply Prod.ext
    · simpa using hx'
    · simpa using hy'
  rw [heq]
  exact (analyticRelationLattice n).add_mem
    ((analyticRelationLattice n).zsmul_mem (axisTotal_mem_analyticRelationLattice n 0) a)
    ((analyticRelationLattice n).zsmul_mem (axisTotal_mem_analyticRelationLattice n 1) b)

theorem prime_graph_projection_index (p : ℕ) [Fact p.Prime] :
    (analyticRelationLattice (p^(0+1))).relIndex (analyticCycleLattice (p^(0+1))) =
      ((analyticRelationLattice (p^(0+1))).map (signedChartQProjection p 0)).relIndex
        ((analyticCycleLattice (p^(0+1))).map (signedChartQProjection p 0)) := by
  have hk := prime_projection_kernel_le_relation p
  have hs := analyticRelationLattice_le (p^(0+1))
  rw [relative_projection_index (signedChartQProjection p 0) _ _ hs]
  have he : analyticRelationLattice (p^(0+1)) ⊓ (signedChartQProjection p 0).ker =
      analyticCycleLattice (p^(0+1)) ⊓ (signedChartQProjection p 0).ker := by
    rw [inf_eq_right.mpr hk,inf_eq_right.mpr (hk.trans hs)]
  rw [he,AddSubgroup.relIndex_self,mul_one]

#print axioms prime_projection_kernel_le_relation
#print axioms prime_graph_projection_index

end BurnsideRankTwo
