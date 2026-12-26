module

public import BurnsideRankTwo.SimultaneousConcrete
public import BurnsideRankTwo.PowerGridRelationBridge

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088 GridContraction ChainCoordinates

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

/-- Literal coefficient pullback on the entire lower Binary edge group,
before restricting to its cycle subgroup. -/
noncomputable def signedBinaryPeriodicLift (p k : ℕ) [Fact p.Prime] :
    Edges (Binary.A (p^(k+1))) 2 →+ Edges (Binary.A (p^(k+2))) 2 :=
  (binaryEdgeArray (p^(k+2))).symm.toAddMonoidHom.comp
    ((gridEdgePullback (reducePlane p (k+1))).comp
      (binaryEdgeArray (p^(k+1))).toAddMonoidHom)

theorem signedBinaryPeriodicLift_array (p k : ℕ) [Fact p.Prime]
    (e : Edges (Binary.A (p^(k+1))) 2) :
    binaryEdgeArray (p^(k+2)) (signedBinaryPeriodicLift p k e) =
      gridEdgePullback (reducePlane p (k+1)) (binaryEdgeArray (p^(k+1)) e) := by
  simp [signedBinaryPeriodicLift]

theorem signedBinaryPeriodicLift_eq_tau (p k : ℕ) [Fact p.Prime]
    (e : Edges (Binary.A (p^(k+1))) 2)
    (he : e ∈ analyticCycleLattice (p^(k+1))) :
    signedBinaryPeriodicLift p k e =
      signedPeriodicCyclePullback p k (binaryToGridCycle (p^(k+1)) e he) := by
  apply (binaryEdgeArray (p^(k+2))).injective
  rw [signedBinaryPeriodicLift_array,signed_periodic_pullback_binary_array]

theorem signedBinaryPeriodicLift_mem_iff (p k : ℕ) [Fact p.Prime]
    (e : Edges (Binary.A (p^(k+1))) 2) :
    signedBinaryPeriodicLift p k e ∈ analyticRelationLattice (p^(k+2)) ↔
      gridEdgePullback (reducePlane p (k+1)) (binaryEdgeArray (p^(k+1)) e) ∈
        (analyticRelationLattice (p^(k+2))).map (binaryEdgeArray (p^(k+2))).toAddMonoidHom := by
  rw [← signedBinaryPeriodicLift_array]
  constructor
  · intro he
    exact ⟨signedBinaryPeriodicLift p k e,he,rfl⟩
  · rintro ⟨z,hz,hze⟩
    exact ((binaryEdgeArray (p^(k+2))).injective hze) ▸ hz

/-- The two generator families are sufficient for the actual periodic
relation-lift inclusion, without any further closure or index hypothesis. -/
theorem signed_induced_lower_lift_of_generators (p k : ℕ) [Fact p.Prime]
    (hpower : ∀ (t : Binary.A (p^(k+1))) (w : Words 2),
      signedBinaryPeriodicLift p k
        ((trace (Binary.P (p^(k+1))) (w^(p^(k+1)))).cost t) ∈
          analyticRelationLattice (p^(k+2)))
    (hnorm : ∀ (t g : Grid (p^k)) (c : Edges (Binary.A (p^(k+1))) 2),
      c ∈ analyticCycleLattice (p^(k+1)) →
      signedBinaryPeriodicLift p k
        (translatedNorm (binaryInducedEmbed p k t) (binaryInducedEmbed p k g) (p^k) c) ∈
          analyticRelationLattice (p^(k+2))) :
    (signedInducedLower p k).map (signedPeriodicCyclePullback p k) ≤
      analyticRelationLattice (p^(k+2)) := by
  have hspan : AddSubgroup.closure
      (Set.range (fun z : Binary.A (p^(k+1)) × Words 2 =>
        (trace (Binary.P (p^(k+1))) (z.2^(p^(k+1)))).cost z.1) ∪
          inducedNormCycles (binaryInducedEmbed p k) (Binary.P (p^(k+1))) (p^k)) ≤
      (analyticRelationLattice (p^(k+2))).comap (signedBinaryPeriodicLift p k) := by
    rw [AddSubgroup.closure_le]
    rintro _ (⟨⟨t,w⟩,rfl⟩ | ⟨t,g,c,hc,rfl⟩)
    · exact hpower t w
    · exact hnorm t g c hc
  rintro _ ⟨z,hz,rfl⟩
  have hzc : z.val ∈ (analyticCycleLattice (p^(k+1))).map
      (edgeRelabel (binaryGridMulEquiv (p^(k+1))) 2).toAddMonoidHom := by
    rw [binary_analyticCycleLattice_map_grid]
    exact z.property
  obtain ⟨d,hd,hde⟩ := hzc
  have hz' : binaryToGridCycle (p^(k+1)) d hd = z := Subtype.ext hde
  have hr : gridCycleCast (pow_succ' p k) (binaryToGridCycle (p^(k+1)) d hd) ∈
      fineInducedRelations p (p^k) := by
    rw [hz']
    exact hz
  have hmem := hspan (binary_induced_relation_decomposition p k d hd hr)
  change signedBinaryPeriodicLift p k d ∈ analyticRelationLattice (p^(k+2)) at hmem
  rw [signedBinaryPeriodicLift_eq_tau p k d hd,hz'] at hmem
  exact hmem

/-- Array-membership version of the same closure glue matches the primitive
power-lift and cycle-norm-lift lemmas directly. -/
theorem signed_induced_lower_lift_of_array_generators (p k : ℕ) [Fact p.Prime]
    (hpower : ∀ (t : Binary.A (p^(k+1))) (w : Words 2),
      gridEdgePullback (reducePlane p (k+1))
        (binaryEdgeArray (p^(k+1)) ((trace (Binary.P (p^(k+1))) (w^(p^(k+1)))).cost t)) ∈
        (analyticRelationLattice (p^(k+2))).map (binaryEdgeArray (p^(k+2))).toAddMonoidHom)
    (hnorm : ∀ (t g : Grid (p^k)) (c : Edges (Binary.A (p^(k+1))) 2),
      c ∈ analyticCycleLattice (p^(k+1)) →
      gridEdgePullback (reducePlane p (k+1))
        (binaryEdgeArray (p^(k+1))
          (translatedNorm (binaryInducedEmbed p k t) (binaryInducedEmbed p k g) (p^k) c)) ∈
        (analyticRelationLattice (p^(k+2))).map (binaryEdgeArray (p^(k+2))).toAddMonoidHom) :
    (signedInducedLower p k).map (signedPeriodicCyclePullback p k) ≤
      analyticRelationLattice (p^(k+2)) :=
  signed_induced_lower_lift_of_generators p k
    (fun t w => (signedBinaryPeriodicLift_mem_iff p k _).mpr (hpower t w))
    (fun t g c hc => (signedBinaryPeriodicLift_mem_iff p k _).mpr (hnorm t g c hc))

#print axioms signedBinaryPeriodicLift_eq_tau
#print axioms signed_induced_lower_lift_of_generators
#print axioms signed_induced_lower_lift_of_array_generators

end BurnsideRankTwo
