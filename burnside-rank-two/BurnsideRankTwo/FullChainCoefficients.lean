module

public import BurnsideRankTwo.CycleShiftEquivariance

@[expose] public section

namespace BurnsideRankTwo
namespace ChainCoordinates
open OMA.S_mo_485088 GridContraction ResidueTree

theorem deletedFine_shift (p l : ℕ) (hp : 0<p)
    [NeZero p] [NeZero l] [NeZero (p*l)] (t : Grid l)
    (x : FreeAbelianGroup (Grid (p*l))) :
    deletedFine p l hp (shiftVertices (scaleEmbed p l t) x) =
      cellShift t (deletedFine p l hp x) := by
  classical
  induction x using FreeAbelianGroup.induction_on with
  | zero => simp
  | of a =>
    let q := (blockVertexEquiv p l hp a).1
    let r := (blockVertexEquiv p l hp a).2
    have ha : a = fineVertex p l q r := by
      exact ((blockVertexEquiv p l hp).symm_apply_apply a).symm
    rw [ha,shiftVertices,FreeAbelianGroup.map_of_apply,← fineVertex_shift,
      deletedFine,FreeAbelianGroup.lift_apply_of,fineVertex_coords,
      FreeAbelianGroup.lift_apply_of,fineVertex_coords]
    by_cases hr : r = (0,0)
    · simp [deletedVertex,hr]
    · simp [deletedVertex,hr,cellShift,FreeAbelianGroup.map_of_apply]
  | neg z hz => rw [map_neg,map_neg,map_neg,map_neg,hz]
  | add z w hz hw => rw [map_add,map_add,map_add,map_add,hz,hw]

noncomputable def fullChainEquiv (p l : ℕ) (hp : 1<p)
    [NeZero p] [NeZero l] [NeZero (p*l)] :
    Edges (Grid (p*l)) 2 ≃+
      (TreeChains (Grid l) ((0,0) : Vertices p) × Edges (Grid l) 2 ×
        FreeAbelianGroup (Grid l × ExtraEdge p)) :=
  let e := edgeChainCoordinates p l (by omega)
  let v := vertexChainCoordinates p l (by omega)
  e.trans (TreeElimination.coordinates (gridBoundaryEquiv (Grid l) p)
    (ContractionAssembly.restBoundary e v (edgeBoundary (gridProjection (p*l))))
    (ContractionAssembly.extraContract e (gridContract p l)))

theorem fullChainEquiv_coordinates (p l : ℕ) (hp : 1<p)
    [NeZero p] [NeZero l] [NeZero (p*l)] (x : Edges (Grid (p*l)) 2) :
    fullChainEquiv p l hp x =
      (deletedFine p l (by omega) (edgeBoundary (gridProjection (p*l)) x),
        gridContract p l x,(edgeChainCoordinates p l (by omega) x).2.2) := by
  let e := edgeChainCoordinates p l (by omega)
  let v := vertexChainCoordinates p l (by omega)
  let d := edgeBoundary (gridProjection (p*l))
  have hTree (t : TreeChains (Grid l) ((0,0) : Vertices p)) :
      (v (d (e.symm (t,0,0)))).1 = gridBoundaryEquiv (Grid l) p t := by
    change (vertexChainCoordinates p l (by omega) (edgeBoundary (gridProjection (p*l))
      ((edgeChainCoordinates p l (by omega)).symm (t,0,0)))).1 = _
    rw [edgeChainCoordinates_symm_tree,vertexChainCoordinates_fst,treeEmbed_boundary]
    rfl
  have ht (t : TreeChains (Grid l) ((0,0) : Vertices p)) :
      gridContract p l (e.symm (t,0,0))=0 := by
    change gridContract p l ((edgeChainCoordinates p l (by omega)).symm (t,0,0))=0
    rw [edgeChainCoordinates_symm_tree,gridContract,treeEmbed_contract_zero]
  have hc (c : Edges (Grid l) 2) : gridContract p l (e.symm (0,c,0))=c := by
    change gridContract p l ((edgeChainCoordinates p l (by omega)).symm (0,c,0))=c
    rw [edgeChainCoordinates_symm_wrap]
    exact wrapEmbed_contract p l (by omega) c
  have hco (x : Edges (Grid (p*l)) 2) :
      (v (d x)).2 = edgeBoundary (gridProjection l) (gridContract p l x) := by
    change (vertexChainCoordinates p l (by omega) (edgeBoundary (gridProjection (p*l)) x)).2 = _
    rw [vertexChainCoordinates_snd,← contract_boundary (gridProjection (p*l))
      (gridProjection l) (coarseVertex p l) (edgeLabel p l) (edgeLabel_endpoint p l hp)]
    rfl
  have hb := ContractionAssembly.boundary_coordinates e v d (edgeBoundary (gridProjection l))
    (gridContract p l) (gridBoundaryEquiv (Grid l) p) hTree ht hc hco x
  apply Prod.ext
  · have h := congrArg Prod.fst hb
    change (vertexChainCoordinates p l (by omega) (edgeBoundary (gridProjection (p*l)) x)).1 =
      (fullChainEquiv p l hp x).1 at h
    rw [vertexChainCoordinates_fst] at h
    exact h.symm
  · apply Prod.ext
    · change (e x).2.1 + ContractionAssembly.extraContract e (gridContract p l) (e x).2.2 = _
      rw [← ContractionAssembly.contract_coordinates e (gridContract p l) ht hc,
        e.symm_apply_apply]
    · rfl

theorem fullChainEquiv_shift (p l : ℕ) (hp : 1<p)
    [NeZero p] [NeZero l] [NeZero (p*l)] (t : Grid l) (x : Edges (Grid (p*l)) 2) :
    fullChainEquiv p l hp (coarseShift p l t x) =
      CoefficientNorm.prodAction cellShift (CoefficientNorm.prodAction shiftEdges cellShift)
        t (fullChainEquiv p l hp x) := by
  rw [fullChainEquiv_coordinates,fullChainEquiv_coordinates]
  change (deletedFine p l (by omega) (edgeBoundary (gridProjection (p*l)) (coarseShift p l t x)),
    gridContract p l (coarseShift p l t x),(edgeChainCoordinates p l (by omega) (coarseShift p l t x)).2.2) =
    (cellShift t (deletedFine p l (by omega) (edgeBoundary (gridProjection (p*l)) x)),
      shiftEdges t (gridContract p l x),cellShift t (edgeChainCoordinates p l (by omega) x).2.2)
  rw [gridContract_shift p l (by omega),edgeCoordinates_shift]
  unfold coarseShift
  rw [shift_edge_boundary,deletedFine_shift]

/-- Log55 §3(4), coefficient intersection: with the exact cycle
coordinates, membership in the induced edge norm ideal is equivalent
to coarse norm-edge membership and membership in the extra norm ideal. -/
theorem actualCycleEquiv_coeff_mem (p l : ℕ) (hp : 1<p)
    [NeZero p] [NeZero l] [NeZero (p*l)]
    (z : (edgeBoundary (gridProjection (p*l))).ker) :
    z.val ∈ CoefficientNorm.normLattice (coarseShift p l) l ↔
      (actualCycleEquiv p l hp z).1.val ∈ CoefficientNorm.normLattice shiftEdges l ∧
        (actualCycleEquiv p l hp z).2 ∈ CoefficientNorm.normLattice cellShift l := by
  let e := fullChainEquiv p l hp
  let I := CoefficientNorm.normLattice (coarseShift p l) l
  let J := (CoefficientNorm.normLattice (cellShift (Q := Grid l)
    (X := TreeIndex p)) l).prod
      ((CoefficientNorm.normLattice (shiftEdges (D := Grid l) (d := 2)) l).prod
        (CoefficientNorm.normLattice (cellShift (Q := Grid l) (X := ExtraEdge p)) l))
  have he : I.map e.toAddMonoidHom = J := by
    unfold I J e
    rw [CoefficientNorm.normLattice_map_eq _ _ _ (fullChainEquiv_shift p l hp),
      CoefficientNorm.normLattice_prod,CoefficientNorm.normLattice_prod]
  have hm : z.val ∈ I ↔ e z.val ∈ J := by
    constructor
    · intro hz
      rw [← he]
      exact ⟨z.val,hz,rfl⟩
    · intro hz
      rw [← he] at hz
      obtain ⟨x,hx,hxz⟩ := hz
      exact e.injective hxz ▸ hx
  rw [hm]
  unfold J e
  rw [fullChainEquiv_coordinates,show edgeBoundary (gridProjection (p*l)) z.val=0 from z.property,map_zero,
    actualCycleEquiv_coarse,actualCycleEquiv_extra]
  change (0 ∈ _ ∧ gridContract p l z.val ∈ _ ∧ _ ∈ _) ↔ _
  simp

end ChainCoordinates
end BurnsideRankTwo
