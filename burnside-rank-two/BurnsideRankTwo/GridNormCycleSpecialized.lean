module

public import BurnsideRankTwo.GridNormCycleLift
public import BurnsideRankTwo.PowerGridRelationBridge
public import BurnsideRankTwo.CoefficientArrayAlong

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088 GridContraction ChainCoordinates
open scoped BigOperators

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem embedded_scalar_norm_membership (p k : ℕ) [Fact p.Prime]
    (t g : Grid (p^k)) (f : NormPlane p (k+1) → ℤ) :
    CoefficientNorm.cyclicNorm coefficientShift (p^k)
      (Binary.coord (p^(k+1)) (binaryInducedEmbed p k t))
      (Binary.coord (p^(k+1)) (binaryInducedEmbed p k g)) f ∈
      weightedNormLattice (p^k) (inflatedCyclicFamily p k Fact.out) := by
  classical
  let H := (Binary.coord (p^(k+1))).comp (binaryInducedEmbed p k)
  have hexp (v : Grid (p^k)) : (p^k) • (H v).toAdd = 0 := by
    have hv : (H v)^(p^k)=1 := by rw [← map_pow,grid_exponent,map_one]
    exact congrArg Multiplicative.toAdd hv
  have hfam : Set.range (fun v : Grid (p^k) => AddSubgroup.zmultiples (H v).toAdd) =
      inflatedCyclicFamily p k Fact.out := by
    unfold inflatedCyclicFamily
    ext K
    constructor
    · rintro ⟨v,rfl⟩
      refine ⟨v.toAdd,?_⟩
      symm
      change AddSubgroup.zmultiples (Binary.xy (binaryInducedEmbed p k v)) = _
      rw [binaryInducedEmbed_xy]
    · rintro ⟨v,rfl⟩
      refine ⟨Multiplicative.ofAdd v,?_⟩
      change AddSubgroup.zmultiples (Binary.xy (binaryInducedEmbed p k (Multiplicative.ofAdd v))) = _
      rw [binaryInducedEmbed_xy]
      rfl
  have hh : CoefficientNorm.cyclicNorm (fun v => coefficientShift (H v)) (p^k) t g f ∈
      CoefficientNorm.normLattice (fun v => coefficientShift (H v)) (p^k) :=
    AddSubgroup.subset_closure ⟨t,g,f,rfl⟩
  rw [coefficient_normLattice_along_eq_weighted H (p^k) hexp,hfam] at hh
  rw [cyclic_coefficient_along] at hh
  exact hh

/-- The induced norm of any lower graph cycle lifts into the genuine
upper Burnside relation lattice, with all scalar premises discharged. -/
theorem embedded_grid_norm_cycle_lift (p k : ℕ) [Fact p.Prime]
    (t g : Grid (p^k))
    (e : Edges (Binary.A (p^(k+1))) 2)
    (he : e ∈ analyticCycleLattice (p^(k+1))) :
    gridEdgePullback (reducePlane p (k+1))
      (binaryEdgeArray (p^(k+1))
        (translatedNorm (binaryInducedEmbed p k t) (binaryInducedEmbed p k g) (p^k) e))
      ∈ gridRelationLattice (p^(k+2)) := by
  have hf : binaryEdgeArray (p^(k+1)) e ∈ (gridIntBoundary (p^(k+1))).ker := by
    rw [← grid_cycleLattice_transport]
    exact ⟨e,he,rfl⟩
  have hh := grid_norm_cycle_lift_of_scalar p k
    (Binary.coord (p^(k+1)) (binaryInducedEmbed p k t))
    (Binary.coord (p^(k+1)) (binaryInducedEmbed p k g))
    (binaryEdgeArray (p^(k+1)) e) hf (embedded_scalar_norm_membership p k t g)
  rw [translatedNorm_apply_sum,map_sum]
  simp_rw [binaryEdgeArray_shift,Binary.xy_mul,edge_array_xy_pow]
  change gridEdgePullback (reducePlane p (k+1))
    (∑ j ∈ Finset.range (p^k),
      shiftArrayPair (Binary.xy (binaryInducedEmbed p k t) +
        j • Binary.xy (binaryInducedEmbed p k g)) (binaryEdgeArray (p^(k+1)) e))
    ∈ gridRelationLattice (p^(k+2)) at hh
  exact hh

#print axioms embedded_scalar_norm_membership
#print axioms embedded_grid_norm_cycle_lift

end BurnsideRankTwo
