module

public import BurnsideRankTwo.VertexCoordinates

@[expose] public section

namespace BurnsideRankTwo
namespace ChainCoordinates
open OMA.S_mo_485088 GridContraction ResidueTree

def fineVertex (p l : ℕ) (q : Grid l) (r : Vertices p) : Grid (p*l) :=
  Multiplicative.ofAdd (((p*q.toAdd.1.val+r.1.val : ℕ) : ZMod (p*l)),
    ((p*q.toAdd.2.val+r.2.val : ℕ) : ZMod (p*l)))

theorem fineVertex_coords (p l : ℕ) (hp : 0<p) [NeZero l] [NeZero (p*l)]
    (q : Grid l) (r : Vertices p) :
    blockVertexEquiv p l hp (fineVertex p l q r) = (q,r) :=
  (blockVertexEquiv p l hp).apply_symm_apply (q,r)

theorem fineVertex_residue (p l : ℕ) (q : Grid l) (r : Vertices p) :
    residueVal p l (fineVertex p l q r).toAdd.1 = r.1.val ∧
    residueVal p l (fineVertex p l q r).toAdd.2 = r.2.val := by
  constructor
  · change residueVal p l ((p*q.toAdd.1.val+r.1.val : ℕ) : ZMod (p*l)) = _
    rw [residue_natCast,Nat.add_mod]
    simp [Nat.mod_eq_of_lt r.1.isLt]
  · change residueVal p l ((p*q.toAdd.2.val+r.2.val : ℕ) : ZMod (p*l)) = _
    rw [residue_natCast,Nat.add_mod]
    simp [Nat.mod_eq_of_lt r.2.isLt]

/-- Every designated tree edge is exactly the positive fine edge from
the parent residue to the child, in the same coarse cell. -/
theorem fineVertex_treeEndpoint (p l : ℕ) [NeZero p]
    (q : Grid l) (v : TreeIndex p) :
    fineVertex p l q (treeEdge p v).1 *
      gridProjection (p*l) (FreeGroup.of (treeEdge p v).2) =
        fineVertex p l q v.val := by
  by_cases hv : v.val.1.val=0
  · have hy := nonroot_second_nonzero p v hv
    simp only [treeEdge,hv,if_pos rfl,ite_true,gridProjection_y,gridParent]
    change Multiplicative.ofAdd
      (((p*q.toAdd.1.val+(0 : Fin p).val : ℕ) : ZMod (p*l))+0,
       ((p*q.toAdd.2.val+(v.val.2.val-1) : ℕ) : ZMod (p*l))+1) =
      Multiplicative.ofAdd
      (((p*q.toAdd.1.val+v.val.1.val : ℕ) : ZMod (p*l)),
       ((p*q.toAdd.2.val+v.val.2.val : ℕ) : ZMod (p*l)))
    have he : p*q.toAdd.2.val+(v.val.2.val-1)+1 = p*q.toAdd.2.val+v.val.2.val := by omega
    have hc : ((p*q.toAdd.2.val+(v.val.2.val-1) : ℕ) : ZMod (p*l))+1 =
        ((p*q.toAdd.2.val+v.val.2.val : ℕ) : ZMod (p*l)) := by
      simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun x : ℕ => (x : ZMod (p*l))) he
    simp only [Fin.val_zero,hv,add_zero,hc]
  · simp only [treeEdge,hv,if_false,gridProjection_x,gridParent]
    change Multiplicative.ofAdd
      (((p*q.toAdd.1.val+(v.val.1.val-1) : ℕ) : ZMod (p*l))+1,
       ((p*q.toAdd.2.val+v.val.2.val : ℕ) : ZMod (p*l))+0) =
      Multiplicative.ofAdd
      (((p*q.toAdd.1.val+v.val.1.val : ℕ) : ZMod (p*l)),
       ((p*q.toAdd.2.val+v.val.2.val : ℕ) : ZMod (p*l)))
    have he : p*q.toAdd.1.val+(v.val.1.val-1)+1 = p*q.toAdd.1.val+v.val.1.val := by omega
    have hc : ((p*q.toAdd.1.val+(v.val.1.val-1) : ℕ) : ZMod (p*l))+1 =
        ((p*q.toAdd.1.val+v.val.1.val : ℕ) : ZMod (p*l)) := by
      simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun x : ℕ => (x : ZMod (p*l))) he
    simp only [add_zero,hc]

theorem fineVertex_treeLabel (p l : ℕ) [NeZero p]
    (q : Grid l) (v : TreeIndex p) :
    edgeLabel p l (fineVertex p l q (treeEdge p v).1) (treeEdge p v).2 = 1 := by
  have hr := fineVertex_residue p l q (treeEdge p v).1
  by_cases hv : v.val.1.val=0
  · have hy := nonroot_second_nonzero p v hv
    simp only [treeEdge,hv,if_pos rfl,ite_true,gridParent] at hr ⊢
    rw [edgeLabel,if_neg (by decide : (1 : Fin 2) ≠ 0),hr.2]
    have hh : v.val.2.val-1+1 ≠ p := by
      have := v.val.2.isLt
      omega
    rw [if_neg hh]
  · simp only [treeEdge,hv,if_false,gridParent] at hr ⊢
    rw [edgeLabel,if_pos rfl,hr.1]
    have hh : v.val.1.val-1+1 ≠ p := by
      have := v.val.1.isLt
      omega
    rw [if_neg hh]

def treeEmbed (p l : ℕ) [NeZero p] :
    TreeChains (Grid l) ((0,0) : Vertices p) →+ Edges (Grid (p*l)) 2 :=
  FreeAbelianGroup.lift fun z => FreeAbelianGroup.of
    (fineVertex p l z.1 (treeEdge p z.2).1,(treeEdge p z.2).2)

noncomputable def deletedFine (p l : ℕ) (hp : 0<p)
    [NeZero p] [NeZero l] [NeZero (p*l)] :
    FreeAbelianGroup (Grid (p*l)) →+ TreeChains (Grid l) ((0,0) : Vertices p) :=
  FreeAbelianGroup.lift fun a =>
    deletedVertex (0,0) (blockVertexEquiv p l hp a).1 (blockVertexEquiv p l hp a).2

/-- The actual fine graph boundary, restricted to the designated tree
edges and expressed in root-deleted coordinates, is precisely the
unimodular residue-tree boundary, not a rank assumption. -/
theorem treeEmbed_boundary (p l : ℕ) (hp : 0<p)
    [NeZero p] [NeZero l] [NeZero (p*l)]
    (z : TreeChains (Grid l) ((0,0) : Vertices p)) :
    deletedFine p l hp (edgeBoundary (gridProjection (p*l)) (treeEmbed p l z)) =
      treeBoundary ((0,0) : Vertices p) (gridParent p) z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of z =>
    obtain ⟨q,v⟩ := z
    rw [treeEmbed,FreeAbelianGroup.lift_apply_of,edgeBoundary,FreeAbelianGroup.lift_apply_of,
      map_sub,fineVertex_treeEndpoint]
    simp only [deletedFine,FreeAbelianGroup.lift_apply_of,fineVertex_coords,
      treeBoundary,treeEdge]
  | neg z hz => simp only [map_neg,hz]
  | add z t hz ht => simp only [map_add,hz,ht]

theorem treeEmbed_contract_zero (p l : ℕ) [NeZero p]
    (z : TreeChains (Grid l) ((0,0) : Vertices p)) :
    contractEdges (gridProjection l) (coarseVertex p l) (edgeLabel p l) (treeEmbed p l z) = 0 := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of z =>
    obtain ⟨q,v⟩ := z
    rw [treeEmbed,FreeAbelianGroup.lift_apply_of,contractEdges,FreeAbelianGroup.lift_apply_of,
      fineVertex_treeLabel,map_one]
    rfl
  | neg z hz => simp [map_neg,hz]
  | add z t hz ht => simp [map_add,hz,ht]

end ChainCoordinates
end BurnsideRankTwo
