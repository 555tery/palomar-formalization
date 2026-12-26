module

public import BurnsideRankTwo.TauBinaryBridge
public import BurnsideRankTwo.SignedGraphFactorAssembly

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088 GridContraction ChainCoordinates

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

noncomputable def signedPeriodicCyclePullbackFactor (p k : ℕ) [Fact p.Prime] :
    (edgeBoundary (gridProjection (p*(p^k)))).ker →+
      Edges (Binary.A (p^(k+2))) 2 :=
  (signedPeriodicCyclePullback p k).comp (gridCycleCast (pow_succ' p k)).symm.toAddMonoidHom

theorem signedPeriodicCyclePullbackFactor_injective (p k : ℕ) [Fact p.Prime] :
    Function.Injective (signedPeriodicCyclePullbackFactor p k) :=
  (signedPeriodicCyclePullback_injective p k).comp (gridCycleCast (pow_succ' p k)).symm.injective

theorem signedPeriodicCyclePullbackFactor_apply_cast (p k : ℕ) [Fact p.Prime]
    (z : (edgeBoundary (gridProjection (p^(k+1)))).ker) :
    signedPeriodicCyclePullbackFactor p k (gridCycleCast (pow_succ' p k) z) =
      signedPeriodicCyclePullback p k z := by
  simp [signedPeriodicCyclePullbackFactor]

theorem signedPeriodicCyclePullbackFactor_map (p k : ℕ) [Fact p.Prime]
    (F : AddSubgroup (edgeBoundary (gridProjection (p*(p^k)))).ker) :
    F.map (signedPeriodicCyclePullbackFactor p k) =
      (F.map (gridCycleCast (pow_succ' p k)).symm.toAddMonoidHom).map
        (signedPeriodicCyclePullback p k) := by
  rw [signedPeriodicCyclePullbackFactor,AddSubgroup.map_map]

theorem signedPeriodicCyclePullbackFactor_map_top (p k : ℕ) [Fact p.Prime] :
    (⊤ : AddSubgroup (edgeBoundary (gridProjection (p*(p^k)))).ker).map
      (signedPeriodicCyclePullbackFactor p k) =
    (⊤ : AddSubgroup (edgeBoundary (gridProjection (p^(k+1)))).ker).map
      (signedPeriodicCyclePullback p k) := by
  ext e
  constructor
  · rintro ⟨z,_,rfl⟩
    exact ⟨(gridCycleCast (pow_succ' p k)).symm z,AddSubgroup.mem_top _,rfl⟩
  · rintro ⟨z,_,rfl⟩
    exact ⟨gridCycleCast (pow_succ' p k) z,AddSubgroup.mem_top _,
      signedPeriodicCyclePullbackFactor_apply_cast p k z⟩

theorem signedPeriodicCyclePullbackFactor_mem_iff (p k : ℕ) [Fact p.Prime]
    (F : AddSubgroup (edgeBoundary (gridProjection (p*(p^k)))).ker)
    (e : Edges (Binary.A (p^(k+2))) 2) :
    e ∈ F.map (signedPeriodicCyclePullbackFactor p k) ↔
      ∃ z : (edgeBoundary (gridProjection (p^(k+1)))).ker,
        gridCycleCast (pow_succ' p k) z ∈ F ∧ signedPeriodicCyclePullback p k z=e := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨(gridCycleCast (pow_succ' p k)).symm z,
      by simpa using hz,rfl⟩
  · rintro ⟨z,hz,he⟩
    exact ⟨gridCycleCast (pow_succ' p k) z,hz,
      (signedPeriodicCyclePullbackFactor_apply_cast p k z).trans he⟩

theorem signed_factor_pullback_binary_array (p k : ℕ) [Fact p.Prime]
    (d : Edges (Binary.A (p^(k+1))) 2)
    (hd : d ∈ analyticCycleLattice (p^(k+1))) :
    binaryEdgeArray (p^(k+2))
      (signedPeriodicCyclePullbackFactor p k
        (gridCycleCast (pow_succ' p k) (binaryToGridCycle (p^(k+1)) d hd))) =
      gridEdgePullback (reducePlane p (k+1)) (binaryEdgeArray (p^(k+1)) d) := by
  rw [signedPeriodicCyclePullbackFactor_apply_cast]
  exact signed_periodic_pullback_binary_array p k d hd

theorem signed_scalar_graph_factors_of_cast_periodic (p k : ℕ) [Fact p.Prime]
    (hperiodicCycle : analyticCycleLattice (p^(k+2)) ⊓
      (signedPairGraphProjection p (k+1)).ker =
        (⊤ : AddSubgroup (edgeBoundary (gridProjection (p^(k+1)))).ker).map
          (signedPeriodicCyclePullback p k))
    (hperiodicRelation : analyticRelationLattice (p^(k+2)) ⊓
      (signedPairGraphProjection p (k+1)).ker =
      ((fineInducedRelations p (p^k)).map
        (gridCycleCast (pow_succ' p k)).symm.toAddMonoidHom).map
          (signedPeriodicCyclePullback p k)) :
    ∃ t g : ℕ,
      scalarIndex p (k+2) = p^t * (scalarIndex p k)^(p^2) ∧
      (analyticRelationLattice (p^(k+2))).relIndex (analyticCycleLattice (p^(k+2))) =
        p^g * (analyticRelationLattice (p^k)).relIndex (analyticCycleLattice (p^k)) *
          (scalarIndex p k)^(p^2-1) ∧
      2*t + (p+1)*(p^(k+1))^2 =
        (k+2)*((p^(k+1))^2*(p^2-1)) + 2*(p^(k+1))^2 ∧
      g+(p+1)*p^(k+1)=t+2 := by
  apply signed_scalar_graph_factors_of_periodic p k (signedPeriodicCyclePullbackFactor p k)
    (signedPeriodicCyclePullbackFactor_injective p k)
  · rw [signedPeriodicCyclePullbackFactor_map_top]
    exact hperiodicCycle
  · rw [signedPeriodicCyclePullbackFactor_map]
    exact hperiodicRelation

#print axioms signedPeriodicCyclePullbackFactor_injective
#print axioms signedPeriodicCyclePullbackFactor_map_top
#print axioms signedPeriodicCyclePullbackFactor_mem_iff
#print axioms signed_factor_pullback_binary_array
#print axioms signed_scalar_graph_factors_of_cast_periodic

end BurnsideRankTwo
