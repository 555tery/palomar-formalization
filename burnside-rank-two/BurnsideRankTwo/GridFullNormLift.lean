module

public import BurnsideRankTwo.GridNormArbitraryLength
public import BurnsideRankTwo.PowerGridRelationBridge
public import BurnsideRankTwo.PrimitiveFactorization

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088
open scoped BigOperators

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

/-- Even a full lower m-norm of a cycle lifts to an upper relation. -/
theorem full_grid_norm_cycle_lift (p k : ℕ) [Fact p.Prime]
    (t g : Binary.A (p^(k+1)))
    (e : Edges (Binary.A (p^(k+1))) 2)
    (he : e ∈ analyticCycleLattice (p^(k+1))) :
    gridEdgePullback (reducePlane p (k+1))
      (binaryEdgeArray (p^(k+1)) (translatedNorm t g (p^(k+1)) e))
      ∈ gridRelationLattice (p^(k+2)) := by
  have hf : binaryEdgeArray (p^(k+1)) e ∈ (gridIntBoundary (p^(k+1))).ker := by
    rw [← grid_cycleLattice_transport]
    exact ⟨e,he,rfl⟩
  have hs (h : NormPlane p (k+1) → ℤ) :
      CoefficientNorm.cyclicNorm coefficientShift (p^(k+1))
        (Binary.coord (p^(k+1)) t) (Binary.coord (p^(k+1)) g) h ∈
          weightedNormLattice (p^k) (inflatedCyclicFamily p k Fact.out) := by
    have hexp (v : NormPlane p (k+1)) : (p^(k+1)) • v=0 := by
      apply Prod.ext
      · change (p^(k+1)) • v.1 = 0
        rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
      · change (p^(k+1)) • v.2 = 0
        rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    have hm : CoefficientNorm.cyclicNorm coefficientShift (p^(k+1))
        (Binary.coord (p^(k+1)) t) (Binary.coord (p^(k+1)) g) h ∈
          CoefficientNorm.normLattice coefficientShift (p^(k+1)) :=
      AddSubgroup.subset_closure ⟨Binary.coord (p^(k+1)) t,
        Binary.coord (p^(k+1)) g,h,rfl⟩
    rw [coefficient_normLattice_eq_weighted _ hexp] at hm
    exact full_norm_le_inflated_lower_norms p k hm
  have hh := grid_norm_cycle_lift_of_scalar_length p k (p^(k+1))
    (Binary.coord (p^(k+1)) t) (Binary.coord (p^(k+1)) g)
    (binaryEdgeArray (p^(k+1)) e) hf hs
  rw [translatedNorm_apply_sum,map_sum]
  simp_rw [binaryEdgeArray_shift,Binary.xy_mul,edge_array_xy_pow]
  change gridEdgePullback (reducePlane p (k+1))
    (∑ j ∈ Finset.range (p^(k+1)),
      shiftArrayPair (Binary.xy t + j • Binary.xy g) (binaryEdgeArray (p^(k+1)) e))
    ∈ gridRelationLattice (p^(k+2)) at hh
  exact hh

#print axioms full_grid_norm_cycle_lift

end BurnsideRankTwo
