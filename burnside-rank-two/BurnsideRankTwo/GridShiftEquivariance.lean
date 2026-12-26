module

public import BurnsideRankTwo.ConcreteCycleDecomposition
public import BurnsideRankTwo.InducedPowerNorms

@[expose] public section

namespace BurnsideRankTwo
namespace ChainCoordinates
open OMA.S_mo_485088 GridContraction ResidueTree

def cellShift {Q X : Type} [Group Q] (t : Q) :
    FreeAbelianGroup (Q × X) →+ FreeAbelianGroup (Q × X) :=
  FreeAbelianGroup.map fun z => (t*z.1,z.2)

theorem fineVertex_shift (p l : ℕ) [NeZero l] (t q : Grid l) (r : Vertices p) :
    fineVertex p l (t*q) r = scaleEmbed p l t * fineVertex p l q r := by
  have he (x : ZMod l) (a : Fin p) :
      ((p*x.val+a.val : ℕ) : ZMod (p*l)) = scaleCoord p l x + (a.val : ZMod (p*l)) := by
    rw [scaleCoord,Nat.cast_add]
  change Multiplicative.ofAdd
    (((p*(t.toAdd.1+q.toAdd.1).val+r.1.val : ℕ) : ZMod (p*l)),
     ((p*(t.toAdd.2+q.toAdd.2).val+r.2.val : ℕ) : ZMod (p*l))) =
      Multiplicative.ofAdd
    (scaleCoord p l t.toAdd.1+((p*q.toAdd.1.val+r.1.val : ℕ) : ZMod (p*l)),
     scaleCoord p l t.toAdd.2+((p*q.toAdd.2.val+r.2.val : ℕ) : ZMod (p*l)))
  rw [he,he,he,he,scaleCoord_add,scaleCoord_add,add_assoc,add_assoc]

theorem edgeCoordinates_inv_tree_shift (p l : ℕ) (hp : 0<p)
    [NeZero p] [NeZero l] [NeZero (p*l)]
    (t : Grid l) (z : TreeChains (Grid l) ((0,0) : Vertices p)) :
    (edgeChainCoordinates p l hp).symm (cellShift t z,0,0) =
      coarseShift p l t ((edgeChainCoordinates p l hp).symm (z,0,0)) := by
  let f : TreeChains (Grid l) ((0,0) : Vertices p) →+ Edges (Grid (p*l)) 2 :=
    (edgeChainCoordinates p l hp).symm.toAddMonoidHom.comp ContractionAssembly.treeInsert
  change f (cellShift t z) = coarseShift p l t (f z)
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of z =>
    obtain ⟨q,v⟩ := z
    change (edgeChainCoordinates p l hp).symm ((cellShift t) (FreeAbelianGroup.of (q,v)),0,0) = coarseShift p l t ((edgeChainCoordinates p l hp).symm (FreeAbelianGroup.of (q,v),0,0))
    rw [cellShift,FreeAbelianGroup.map_of_apply,edgeChainCoordinates_inv_tree,
      edgeChainCoordinates_inv_tree]
    change FreeAbelianGroup.of (fineVertex p l (t*q) (treeEdge p v).1,(treeEdge p v).2) =
      shiftEdges (scaleEmbed p l t) (FreeAbelianGroup.of (fineVertex p l q (treeEdge p v).1,(treeEdge p v).2))
    rw [shiftEdges,FreeAbelianGroup.lift_apply_of,fineVertex_shift]
  | neg z hz => rw [map_neg,map_neg,map_neg,map_neg,hz]
  | add z w hz hw => rw [map_add,map_add,map_add,map_add,hz,hw]

theorem edgeCoordinates_inv_wrap_shift (p l : ℕ) (hp : 0<p)
    [NeZero p] [NeZero l] [NeZero (p*l)]
    (t : Grid l) (z : Edges (Grid l) 2) :
    (edgeChainCoordinates p l hp).symm (0,shiftEdges t z,0) =
      coarseShift p l t ((edgeChainCoordinates p l hp).symm (0,z,0)) := by
  let f : Edges (Grid l) 2 →+ Edges (Grid (p*l)) 2 :=
    (edgeChainCoordinates p l hp).symm.toAddMonoidHom.comp ContractionAssembly.coarseInsert
  change f (shiftEdges t z) = coarseShift p l t (f z)
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of z =>
    obtain ⟨q,i⟩ := z
    change (edgeChainCoordinates p l hp).symm (0,(shiftEdges t) (FreeAbelianGroup.of (q,i)),0) = coarseShift p l t ((edgeChainCoordinates p l hp).symm (0,FreeAbelianGroup.of (q,i),0))
    rw [shiftEdges,FreeAbelianGroup.lift_apply_of,edgeChainCoordinates_inv_wrap,
      edgeChainCoordinates_inv_wrap]
    change FreeAbelianGroup.of (fineVertex p l (t*q) (distinguishedWrap p i).1,i) =
      shiftEdges (scaleEmbed p l t) (FreeAbelianGroup.of (fineVertex p l q (distinguishedWrap p i).1,i))
    rw [shiftEdges,FreeAbelianGroup.lift_apply_of,fineVertex_shift]
  | neg z hz => rw [map_neg,map_neg,map_neg,map_neg,hz]
  | add z w hz hw => rw [map_add,map_add,map_add,map_add,hz,hw]

theorem edgeCoordinates_inv_extra_shift (p l : ℕ) (hp : 0<p)
    [NeZero p] [NeZero l] [NeZero (p*l)]
    (t : Grid l) (z : FreeAbelianGroup (Grid l × ExtraEdge p)) :
    (edgeChainCoordinates p l hp).symm (0,0,cellShift t z) =
      coarseShift p l t ((edgeChainCoordinates p l hp).symm (0,0,z)) := by
  let f : FreeAbelianGroup (Grid l × ExtraEdge p) →+ Edges (Grid (p*l)) 2 :=
    (edgeChainCoordinates p l hp).symm.toAddMonoidHom.comp ContractionAssembly.extraInsert
  change f (cellShift t z) = coarseShift p l t (f z)
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of z =>
    obtain ⟨q,v⟩ := z
    change (edgeChainCoordinates p l hp).symm (0,0,(cellShift t) (FreeAbelianGroup.of (q,v))) = coarseShift p l t ((edgeChainCoordinates p l hp).symm (0,0,FreeAbelianGroup.of (q,v)))
    rw [cellShift,FreeAbelianGroup.map_of_apply,edgeChainCoordinates_inv_extra,
      edgeChainCoordinates_inv_extra]
    change FreeAbelianGroup.of (fineVertex p l (t*q) v.val.1,v.val.2) =
      shiftEdges (scaleEmbed p l t) (FreeAbelianGroup.of (fineVertex p l q v.val.1,v.val.2))
    rw [shiftEdges,FreeAbelianGroup.lift_apply_of,fineVertex_shift]
  | neg z hz => rw [map_neg,map_neg,map_neg,map_neg,hz]
  | add z w hz hw => rw [map_add,map_add,map_add,map_add,hz,hw]


/-- Every variable of the residue-grid edge coordinate change carries the
ordinary coarse translation action, including the p²−1 extra variables. -/
theorem edgeCoordinates_inv_shift (p l : ℕ) (hp : 0<p)
    [NeZero p] [NeZero l] [NeZero (p*l)] (t : Grid l)
    (a : TreeChains (Grid l) ((0,0) : Vertices p)) (b : Edges (Grid l) 2)
    (c : FreeAbelianGroup (Grid l × ExtraEdge p)) :
    (edgeChainCoordinates p l hp).symm (cellShift t a,shiftEdges t b,cellShift t c) =
      coarseShift p l t ((edgeChainCoordinates p l hp).symm (a,b,c)) := by
  let e := edgeChainCoordinates p l hp
  have he (x : TreeChains (Grid l) ((0,0) : Vertices p)) (y : Edges (Grid l) 2)
      (z : FreeAbelianGroup (Grid l × ExtraEdge p)) :
      (x,y,z)=(x,0,0)+(0,y,0)+(0,0,z) := by simp
  conv_lhs => rw [he,map_add,map_add]
  rw [edgeCoordinates_inv_tree_shift,edgeCoordinates_inv_wrap_shift,
    edgeCoordinates_inv_extra_shift,← map_add,← map_add,← map_add,← map_add,← he]

theorem edgeCoordinates_shift (p l : ℕ) (hp : 0<p)
    [NeZero p] [NeZero l] [NeZero (p*l)] (t : Grid l) (x : Edges (Grid (p*l)) 2) :
    edgeChainCoordinates p l hp (coarseShift p l t x) =
      (cellShift t (edgeChainCoordinates p l hp x).1,
        shiftEdges t (edgeChainCoordinates p l hp x).2.1,
        cellShift t (edgeChainCoordinates p l hp x).2.2) := by
  apply (edgeChainCoordinates p l hp).symm.injective
  rw [AddEquiv.symm_apply_apply,edgeCoordinates_inv_shift]
  have he : ((edgeChainCoordinates p l hp x).1,(edgeChainCoordinates p l hp x).2.1,
    (edgeChainCoordinates p l hp x).2.2)=edgeChainCoordinates p l hp x := by rfl
  rw [he,AddEquiv.symm_apply_apply]

end ChainCoordinates
end BurnsideRankTwo
