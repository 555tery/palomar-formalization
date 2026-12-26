module

public import BurnsideRankTwo.TreeBoundaryConcrete
public import BurnsideRankTwo.ContractionAssembly
public import BurnsideRankTwo.GraphPowerSpan

@[expose] public section

namespace BurnsideRankTwo
namespace ChainCoordinates
open OMA.S_mo_485088 GridContraction ResidueTree

theorem vertexChainCoordinates_fst (p l : ℕ) (hp : 0<p)
    [NeZero p] [NeZero l] [NeZero (p*l)]
    (z : FreeAbelianGroup (Grid (p*l))) :
    (vertexChainCoordinates p l hp z).1 = deletedFine p l hp z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero,map_zero];rfl
  | of a =>
    change (vertexCoordinates _ (FreeAbelianGroup.map (blockVertexEquiv p l hp)
      (FreeAbelianGroup.of a))).1 = _
    rw [FreeAbelianGroup.map_of_apply,vertexCoordinates_basis,
      deletedFine,FreeAbelianGroup.lift_apply_of]
  | neg z hz =>
    rw [map_neg,map_neg]
    change -(vertexChainCoordinates p l hp (FreeAbelianGroup.of z)).1 = _
    rw [hz]
  | add z t hz ht =>
    rw [map_add,map_add]
    change (vertexChainCoordinates p l hp z).1+(vertexChainCoordinates p l hp t).1 = _
    rw [hz,ht]

theorem vertexChainCoordinates_snd (p l : ℕ) (hp : 0<p)
    [NeZero p] [NeZero l] [NeZero (p*l)]
    (z : FreeAbelianGroup (Grid (p*l))) :
    (vertexChainCoordinates p l hp z).2 = contractVertices (coarseVertex p l) z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero,map_zero];rfl
  | of a =>
    change (vertexCoordinates _ (FreeAbelianGroup.map (blockVertexEquiv p l hp)
      (FreeAbelianGroup.of a))).2 = _
    rw [FreeAbelianGroup.map_of_apply,vertexCoordinates_basis,
      contractVertices,FreeAbelianGroup.lift_apply_of]
    rfl
  | neg z hz =>
    rw [map_neg,map_neg]
    change -(vertexChainCoordinates p l hp (FreeAbelianGroup.of z)).2 = _
    rw [hz]
  | add z t hz ht =>
    rw [map_add,map_add]
    change (vertexChainCoordinates p l hp z).2+(vertexChainCoordinates p l hp t).2 = _
    rw [hz,ht]

theorem edgeChainCoordinates_symm_tree (p l : ℕ) (hp : 0<p)
    [NeZero p] [NeZero l] [NeZero (p*l)]
    (z : TreeChains (Grid l) ((0,0) : Vertices p)) :
    (edgeChainCoordinates p l hp).symm (z,0,0) = treeEmbed p l z := by
  let f : TreeChains (Grid l) ((0,0) : Vertices p) →+ Edges (Grid (p*l)) 2 :=
    (edgeChainCoordinates p l hp).symm.toAddMonoidHom.comp ContractionAssembly.treeInsert
  change f z = treeEmbed p l z
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of z =>
    obtain ⟨q,v⟩ := z
    change (edgeChainCoordinates p l hp).symm (FreeAbelianGroup.of (q,v),0,0) =
      treeEmbed p l (FreeAbelianGroup.of (q,v))
    rw [edgeChainCoordinates_inv_tree,treeEmbed,FreeAbelianGroup.lift_apply_of]
    rfl
  | neg z hz => rw [map_neg,map_neg,hz]
  | add z t hz ht => rw [map_add,map_add,hz,ht]

def wrapEmbed (p l : ℕ) [NeZero p] : Edges (Grid l) 2 →+ Edges (Grid (p*l)) 2 :=
  FreeAbelianGroup.lift fun z => FreeAbelianGroup.of
    (fineVertex p l z.1 (distinguishedWrap p z.2).1,z.2)

theorem edgeChainCoordinates_symm_wrap (p l : ℕ) (hp : 0<p)
    [NeZero p] [NeZero l] [NeZero (p*l)] (z : Edges (Grid l) 2) :
    (edgeChainCoordinates p l hp).symm (0,z,0) = wrapEmbed p l z := by
  let f : Edges (Grid l) 2 →+ Edges (Grid (p*l)) 2 :=
    (edgeChainCoordinates p l hp).symm.toAddMonoidHom.comp ContractionAssembly.coarseInsert
  change f z = wrapEmbed p l z
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of z =>
    obtain ⟨q,i⟩ := z
    change (edgeChainCoordinates p l hp).symm (0,FreeAbelianGroup.of (q,i),0) =
      wrapEmbed p l (FreeAbelianGroup.of (q,i))
    rw [edgeChainCoordinates_inv_wrap,wrapEmbed,FreeAbelianGroup.lift_apply_of]
    rfl
  | neg z hz => rw [map_neg,map_neg,hz]
  | add z t hz ht => rw [map_add,map_add,hz,ht]

theorem fineVertex_wrapLabel (p l : ℕ) [NeZero p] (q : Grid l) (i : Fin 2) :
    edgeLabel p l (fineVertex p l q (distinguishedWrap p i).1) i = FreeGroup.of i := by
  have hr := fineVertex_residue p l q (distinguishedWrap p i).1
  have hi : i=0 ∨ i=1 := by
    by_cases h : i=0
    · exact Or.inl h
    · right
      have hv : i.val ≠ 0 := fun hv => h (Fin.ext hv)
      apply Fin.ext
      omega
  rcases hi with rfl|rfl
  · rw [edgeLabel,if_pos rfl,hr.1]
    change (if p-1+1=p then FreeGroup.of (0 : Fin 2) else 1) = FreeGroup.of 0
    rw [if_pos (by have := NeZero.pos p; omega)]
  · rw [edgeLabel,if_neg (by decide : (1 : Fin 2) ≠ 0),hr.2]
    have he : (distinguishedWrap p 1).1.2.val=p-1 := by
      rw [distinguishedWrap,if_neg (by decide : (1 : Fin 2) ≠ 0)]
      rfl
    rw [he,if_pos (by have := NeZero.pos p; omega)]

theorem wrapEmbed_contract (p l : ℕ) (hp : 0<p)
    [NeZero p] [NeZero l] [NeZero (p*l)] (z : Edges (Grid l) 2) :
    gridContract p l (wrapEmbed p l z) = z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of z =>
    obtain ⟨q,i⟩ := z
    rw [wrapEmbed,FreeAbelianGroup.lift_apply_of,gridContract,contractEdges,
      FreeAbelianGroup.lift_apply_of,fineVertex_wrapLabel]
    have he : coarseVertex p l (fineVertex p l q (distinguishedWrap p i).1)=q := by
      change (blockVertexEquiv p l hp (fineVertex p l q (distinguishedWrap p i).1)).1=q
      rw [fineVertex_coords]
    rw [he]
    change C (gridProjection l) (AddMonoidHom.id _) q (FreeGroup.of i) = _
    rw [cgen,AddMonoidHom.id_apply]
  | neg z hz => rw [map_neg,map_neg,hz]
  | add z t hz ht => rw [map_add,map_add,hz,ht]

/-- Exact additive cycle lattice decomposition for the actual fine and
coarse Cayley graph, not an abstract dimension count. -/
noncomputable def actualCycleEquiv (p l : ℕ) (hp : 1<p)
    [NeZero p] [NeZero l] [NeZero (p*l)] :
    (edgeBoundary (gridProjection (p*l))).ker ≃+
      ((edgeBoundary (gridProjection l)).ker ×
        FreeAbelianGroup (Grid l × ExtraEdge p)) := by
  have hp0 : 0<p := by omega
  refine ContractionAssembly.cycleEquiv (edgeChainCoordinates p l hp0)
    (vertexChainCoordinates p l hp0) (edgeBoundary (gridProjection (p*l)))
    (edgeBoundary (gridProjection l)) (gridContract p l) (gridBoundaryEquiv (Grid l) p)
    ?_ ?_ ?_ ?_
  · intro t
    rw [edgeChainCoordinates_symm_tree,vertexChainCoordinates_fst,treeEmbed_boundary]
    rfl
  · intro t
    rw [edgeChainCoordinates_symm_tree,gridContract,treeEmbed_contract_zero]
  · intro c
    rw [edgeChainCoordinates_symm_wrap]
    exact wrapEmbed_contract p l hp0 c
  · intro z
    rw [vertexChainCoordinates_snd,← contract_boundary (gridProjection (p*l))
      (gridProjection l) (coarseVertex p l) (edgeLabel p l) (edgeLabel_endpoint p l hp)]
    rfl

#print axioms actualCycleEquiv
end ChainCoordinates
end BurnsideRankTwo
