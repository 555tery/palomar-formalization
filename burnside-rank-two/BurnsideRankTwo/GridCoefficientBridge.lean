module

public import BurnsideRankTwo.GridLowerBridge
public import BurnsideRankTwo.CoefficientArrayAlong
public import BurnsideRankTwo.EdgeArrayShift
public import BurnsideRankTwo.GraphContractionIndices

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088 GridContraction ChainCoordinates

variable {D E M : Type} [Group D] [Group E] [AddCommGroup M]

theorem normLattice_reparam (e : D ≃* E) (rho : E → M →+ M) (n : ℕ) :
    CoefficientNorm.normLattice (fun t => rho (e t)) n = CoefficientNorm.normLattice rho n := by
  unfold CoefficientNorm.normLattice
  congr 1
  ext x
  constructor
  · rintro ⟨t,g,z,rfl⟩
    refine ⟨e t,e g,z,?_⟩
    rw [CoefficientNorm.cyclicNorm_apply,CoefficientNorm.cyclicNorm_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul,map_pow]
  · rintro ⟨t,g,z,rfl⟩
    obtain ⟨a,rfl⟩ := e.surjective t
    obtain ⟨b,rfl⟩ := e.surjective g
    refine ⟨a,b,z,?_⟩
    rw [CoefficientNorm.cyclicNorm_apply,CoefficientNorm.cyclicNorm_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul,map_pow]

theorem edgeRelabel_coefficient_norm (e : D ≃* E) (d n : ℕ) :
    (CoefficientNorm.normLattice (shiftEdges (D:=D) (d:=d)) n).map
      (edgeRelabel e d).toAddMonoidHom =
      CoefficientNorm.normLattice (shiftEdges (D:=E) (d:=d)) n := by
  rw [CoefficientNorm.normLattice_map_eq _ (fun t => shiftEdges (e t)) (edgeRelabel e d)
    (edgeRelabel_shift e),normLattice_reparam]

noncomputable def gridSignedEdgeArray (n : ℕ) [NeZero n] :
    Edges (Grid n) 2 ≃+ (((ZMod n × ZMod n) → ℤ) × ((ZMod n × ZMod n) → ℤ)) :=
  (edgeRelabel (binaryGridMulEquiv n) 2).symm.trans (binaryEdgeArray n)

theorem gridSignedEdgeArray_relabel (n : ℕ) [NeZero n] (e : Edges (Binary.A n) 2) :
    gridSignedEdgeArray n (edgeRelabel (binaryGridMulEquiv n) 2 e)=binaryEdgeArray n e := by
  simp [gridSignedEdgeArray]

theorem gridSignedEdgeArray_shift (n : ℕ) [NeZero n] (t : Grid n) (e : Edges (Grid n) 2) :
    gridSignedEdgeArray n (shiftEdges t e)=shiftArrayPair t.toAdd (gridSignedEdgeArray n e) := by
  obtain ⟨a,rfl⟩ := (binaryGridMulEquiv n).surjective t
  obtain ⟨z,rfl⟩ := (edgeRelabel (binaryGridMulEquiv n) 2).surjective e
  rw [← edgeRelabel_shift,gridSignedEdgeArray_relabel,gridSignedEdgeArray_relabel,
    binaryEdgeArray_shift]
  rfl

theorem grid_signedEdge_norm_along_eq_weighted {Q : Type} [Group Q]
    (m n : ℕ) [NeZero m] (h : Q →* Grid m)
    (hexp : ∀ g : Q, n • (h g).toAdd=0) :
    (CoefficientNorm.normLattice (fun t => shiftEdges (d:=2) (h t)) n).map
        (gridSignedEdgeArray m).toAddMonoidHom =
      (weightedNormLattice n (Set.range (fun g : Q => AddSubgroup.zmultiples (h g).toAdd))).prod
      (weightedNormLattice n (Set.range (fun g : Q => AddSubgroup.zmultiples (h g).toAdd))) := by
  let rho : Q → ((ZMod m × ZMod m) → ℤ) →+ ((ZMod m × ZMod m) → ℤ) :=
    fun t => coefficientShift (h t)
  have he (t : Q) (z : Edges (Grid m) 2) :
      gridSignedEdgeArray m (shiftEdges (h t) z) =
        CoefficientNorm.prodAction rho rho t (gridSignedEdgeArray m z) := by
    rw [gridSignedEdgeArray_shift]
    rfl
  rw [CoefficientNorm.normLattice_map_eq _ _ _ he,CoefficientNorm.normLattice_prod]
  unfold rho
  rw [coefficient_normLattice_along_eq_weighted h n hexp]

theorem grid_signedEdge_norm_along_mem_iff {Q : Type} [Group Q]
    (m n : ℕ) [NeZero m] (h : Q →* Grid m)
    (hexp : ∀ g : Q, n • (h g).toAdd=0) (e : Edges (Grid m) 2) :
    e ∈ CoefficientNorm.normLattice (fun t => shiftEdges (d:=2) (h t)) n ↔
      (gridSignedEdgeArray m e).1 ∈ weightedNormLattice n
        (Set.range (fun g : Q => AddSubgroup.zmultiples (h g).toAdd)) ∧
      (gridSignedEdgeArray m e).2 ∈ weightedNormLattice n
        (Set.range (fun g : Q => AddSubgroup.zmultiples (h g).toAdd)) := by
  let I := CoefficientNorm.normLattice (fun t => shiftEdges (d:=2) (h t)) n
  let W := weightedNormLattice n (Set.range (fun g : Q => AddSubgroup.zmultiples (h g).toAdd))
  change e ∈ I ↔ gridSignedEdgeArray m e ∈ W.prod W
  rw [← grid_signedEdge_norm_along_eq_weighted m n h hexp]
  constructor
  · intro he
    exact ⟨e,he,rfl⟩
  · rintro ⟨z,hz,hze⟩
    exact ((gridSignedEdgeArray m).injective hze) ▸ hz

theorem grid_signedEdge_norm_mem_iff (n : ℕ) [NeZero n] (e : Edges (Grid n) 2) :
    e ∈ CoefficientNorm.normLattice (shiftEdges (D:=Grid n) (d:=2)) n ↔
      (gridSignedEdgeArray n e).1 ∈ weightedNormLattice n
        (Set.range (fun g : ZMod n × ZMod n => AddSubgroup.zmultiples g)) ∧
      (gridSignedEdgeArray n e).2 ∈ weightedNormLattice n
        (Set.range (fun g : ZMod n × ZMod n => AddSubgroup.zmultiples g)) := by
  have hexp : ∀ g : Grid n, n • ((MonoidHom.id (Grid n)) g).toAdd=0 := by
    intro g
    exact congrArg Multiplicative.toAdd (grid_exponent n g)
  have hh := grid_signedEdge_norm_along_mem_iff n n (MonoidHom.id (Grid n)) hexp e
  change _ ↔ _ at hh
  exact hh

theorem fineInducedIntersection_iff_signed_arrays (p l : ℕ) [NeZero l] [NeZero (p*l)]
    (z : (edgeBoundary (gridProjection (p*l))).ker) :
    z ∈ fineInducedIntersection p l ↔
      (gridSignedEdgeArray (p*l) z.val).1 ∈ weightedNormLattice l
        (Set.range (fun g : Grid l => AddSubgroup.zmultiples (scaleEmbed p l g).toAdd)) ∧
      (gridSignedEdgeArray (p*l) z.val).2 ∈ weightedNormLattice l
        (Set.range (fun g : Grid l => AddSubgroup.zmultiples (scaleEmbed p l g).toAdd)) := by
  have hexp (g : Grid l) : l • (scaleEmbed p l g).toAdd=0 := by
    have hh : (scaleEmbed p l g)^l=1 := by rw [← map_pow,grid_exponent,map_one]
    exact congrArg Multiplicative.toAdd hh
  exact grid_signedEdge_norm_along_mem_iff (p*l) l (scaleEmbed p l) hexp z.val

theorem binary_signedEdge_norm_mem_iff (n : ℕ) [NeZero n] (e : Edges (Binary.A n) 2) :
    e ∈ CoefficientNorm.normLattice (shiftEdges (D:=Binary.A n) (d:=2)) n ↔
      (binaryEdgeArray n e).1 ∈ weightedNormLattice n
        (Set.range (fun g : ZMod n × ZMod n => AddSubgroup.zmultiples g)) ∧
      (binaryEdgeArray n e).2 ∈ weightedNormLattice n
        (Set.range (fun g : ZMod n × ZMod n => AddSubgroup.zmultiples g)) := by
  let I := CoefficientNorm.normLattice (shiftEdges (D:=Binary.A n) (d:=2)) n
  let r := edgeRelabel (binaryGridMulEquiv n) 2
  have he : e ∈ I ↔ r e ∈ CoefficientNorm.normLattice (shiftEdges (D:=Grid n) (d:=2)) n := by
    rw [← edgeRelabel_coefficient_norm (binaryGridMulEquiv n) 2 n]
    constructor
    · intro he
      exact ⟨e,he,rfl⟩
    · rintro ⟨z,hz,hze⟩
      exact (r.injective hze) ▸ hz
  rw [he,grid_signedEdge_norm_mem_iff]
  unfold r
  rw [gridSignedEdgeArray_relabel]

theorem analyticRelationLattice_le_coefficient_norm (n : ℕ) [NeZero n] :
    analyticRelationLattice n ≤
      CoefficientNorm.normLattice (shiftEdges (D:=Binary.A n) (d:=2)) n := by
  rw [analyticRelationLattice,AddSubgroup.closure_le]
  rintro _ (⟨⟨t,g⟩,rfl⟩ | ⟨t,g,c,hc,rfl⟩)
  · change (trace (Binary.P n) ((Binary.secW g)^n)).cost t ∈ _
    rw [power_trace_as_norm]
    exact AddSubgroup.subset_closure ⟨t,Binary.P n (Binary.secW g),
      (trace (Binary.P n) (Binary.secW g)).cost 1,rfl⟩
  · exact AddSubgroup.subset_closure ⟨t,g,c,rfl⟩

theorem analyticRelationLattice_mem_binary_full_norm (n : ℕ) [NeZero n]
    (e : Edges (Binary.A n) 2) (he : e ∈ analyticRelationLattice n) :
    e ∈ analyticCycleLattice n ∧
      (binaryEdgeArray n e).1 ∈ weightedNormLattice n
        (Set.range (fun g : ZMod n × ZMod n => AddSubgroup.zmultiples g)) ∧
      (binaryEdgeArray n e).2 ∈ weightedNormLattice n
        (Set.range (fun g : ZMod n × ZMod n => AddSubgroup.zmultiples g)) :=
  ⟨analyticRelationLattice_le n he,
    (binary_signedEdge_norm_mem_iff n e).mp (analyticRelationLattice_le_coefficient_norm n he)⟩

theorem coarseIntersection_le_gridLowerRelations_of_binary_defect (n : ℕ) [NeZero n]
    (hdefect : ∀ e : Edges (Binary.A n) 2, e ∈ analyticCycleLattice n →
      (binaryEdgeArray n e).1 ∈ weightedNormLattice n
        (Set.range (fun g : ZMod n × ZMod n => AddSubgroup.zmultiples g)) →
      (binaryEdgeArray n e).2 ∈ weightedNormLattice n
        (Set.range (fun g : ZMod n × ZMod n => AddSubgroup.zmultiples g)) →
      e ∈ analyticRelationLattice n) :
    coarseIntersection n ≤ gridLowerRelations n := by
  intro z hz
  have hc : z.val ∈ (edgeBoundary (gridProjection n)).ker := z.property
  obtain ⟨e,he,hzval⟩ := (show z.val ∈
      (analyticCycleLattice n).map (edgeRelabel (binaryGridMulEquiv n) 2).toAddMonoidHom from
        by rw [binary_analyticCycleLattice_map_grid]; exact hc)
  have hnorm := (grid_signedEdge_norm_mem_iff n z.val).mp hz
  rw [← hzval] at hnorm
  change (gridSignedEdgeArray n (edgeRelabel (binaryGridMulEquiv n) 2 e)).1 ∈ _ ∧
    (gridSignedEdgeArray n (edgeRelabel (binaryGridMulEquiv n) 2 e)).2 ∈ _ at hnorm
  rw [gridSignedEdgeArray_relabel] at hnorm
  have hr := hdefect e he hnorm.1 hnorm.2
  have hh : z.val ∈ (analyticRelationLattice n).map
      (edgeRelabel (binaryGridMulEquiv n) 2).toAddMonoidHom := ⟨e,hr,hzval⟩
  rw [binary_analyticRelationLattice_map_grid,← gridLowerRelations_as_edges] at hh
  obtain ⟨w,hw,hwe⟩ := hh
  exact (Subtype.ext hwe) ▸ hw

#print axioms analyticRelationLattice_mem_binary_full_norm
#print axioms edgeRelabel_coefficient_norm
#print axioms fineInducedIntersection_iff_signed_arrays
#print axioms coarseIntersection_le_gridLowerRelations_of_binary_defect

end BurnsideRankTwo
