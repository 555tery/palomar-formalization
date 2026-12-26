module

public import BurnsideRankTwo.ResidueEdges
public import BurnsideRankTwo.GridContraction

@[expose] public section

namespace BurnsideRankTwo
namespace ChainCoordinates
open OMA.S_mo_485088

variable {A B : Type}

def relabel (e : A ≃ B) : FreeAbelianGroup A ≃+ FreeAbelianGroup B where
  toFun := FreeAbelianGroup.map e
  invFun := FreeAbelianGroup.map e.symm
  left_inv x := by
    induction x using FreeAbelianGroup.induction_on with
    | zero => simp
    | of a => simp [FreeAbelianGroup.map_of_apply]
    | neg x hx => simp only [map_neg, hx]
    | add x y hx hy => simp only [map_add, hx,hy]
  right_inv x := by
    induction x using FreeAbelianGroup.induction_on with
    | zero => simp
    | of a => simp [FreeAbelianGroup.map_of_apply]
    | neg x hx => simp only [map_neg,hx]
    | add x y hx hy => simp only [map_add,hx,hy]
  map_add' := map_add _

def splitSumHom (A B : Type) :
    FreeAbelianGroup (A ⊕ B) →+ (FreeAbelianGroup A × FreeAbelianGroup B) :=
  FreeAbelianGroup.lift fun x =>
    match x with
    | Sum.inl a => (FreeAbelianGroup.of a,0)
    | Sum.inr b => (0,FreeAbelianGroup.of b)

def joinSumHom (A B : Type) :
    (FreeAbelianGroup A × FreeAbelianGroup B) →+ FreeAbelianGroup (A ⊕ B) :=
  (FreeAbelianGroup.map Sum.inl).comp (AddMonoidHom.fst _ _) +
    (FreeAbelianGroup.map Sum.inr).comp (AddMonoidHom.snd _ _)

theorem join_split (x : FreeAbelianGroup (A ⊕ B)) :
    joinSumHom A B (splitSumHom A B x) = x := by
  induction x using FreeAbelianGroup.induction_on with
  | zero => simp
  | of s =>
    rcases s with a|b <;>
      simp [splitSumHom,joinSumHom,FreeAbelianGroup.lift_apply_of,
        FreeAbelianGroup.map_of_apply]
  | neg x hx => simp only [map_neg,hx]
  | add x y hx hy => simp only [map_add,hx,hy]

theorem split_join_left (x : FreeAbelianGroup A) :
    splitSumHom A B (FreeAbelianGroup.map Sum.inl x) = (x,0) := by
  induction x using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero,map_zero]; rfl
  | of a => simp [splitSumHom,FreeAbelianGroup.map_of_apply,FreeAbelianGroup.lift_apply_of]
  | neg x hx => rw [map_neg,map_neg,hx]; rfl
  | add x y hx hy => simp only [map_add,hx,hy]; rfl

theorem split_join_right (y : FreeAbelianGroup B) :
    splitSumHom A B (FreeAbelianGroup.map Sum.inr y) = (0,y) := by
  induction y using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero,map_zero]; rfl
  | of a => simp [splitSumHom,FreeAbelianGroup.map_of_apply,FreeAbelianGroup.lift_apply_of]
  | neg x hx => rw [map_neg,map_neg,hx]; rfl
  | add x y hx hy => simp only [map_add,hx,hy]; rfl

theorem split_join (x : FreeAbelianGroup A × FreeAbelianGroup B) :
    splitSumHom A B (joinSumHom A B x) = x := by
  rcases x with ⟨a,b⟩
  change splitSumHom A B
    (FreeAbelianGroup.map Sum.inl a + FreeAbelianGroup.map Sum.inr b) = (a,b)
  rw [map_add,split_join_left,split_join_right]
  simp

def splitSum (A B : Type) :
    FreeAbelianGroup (A ⊕ B) ≃+ (FreeAbelianGroup A × FreeAbelianGroup B) where
  toFun := splitSumHom A B
  invFun := joinSumHom A B
  left_inv := join_split
  right_inv := split_join
  map_add' := map_add _

/-- Rearrange the fine coordinates into the coarse cell and the residue. -/
def blockVertexEquiv (p l : ℕ) (hp : 0<p) [NeZero l] [NeZero (p*l)] :
    GridContraction.Grid (p*l) ≃ GridContraction.Grid l × ResidueTree.Vertices p where
  toFun x := (Multiplicative.ofAdd
    ((GridContraction.coordinateEquiv p l hp x.toAdd.1).1,
     (GridContraction.coordinateEquiv p l hp x.toAdd.2).1),
    ( (GridContraction.coordinateEquiv p l hp x.toAdd.1).2,
      (GridContraction.coordinateEquiv p l hp x.toAdd.2).2))
  invFun x := Multiplicative.ofAdd
    ((GridContraction.coordinateEquiv p l hp).symm (x.1.toAdd.1,x.2.1),
     (GridContraction.coordinateEquiv p l hp).symm (x.1.toAdd.2,x.2.2))
  left_inv x := by
    change Multiplicative.ofAdd
      ((GridContraction.coordinateEquiv p l hp).symm (GridContraction.coordinateEquiv p l hp x.toAdd.1),
       (GridContraction.coordinateEquiv p l hp).symm (GridContraction.coordinateEquiv p l hp x.toAdd.2)) = x
    simp
  right_inv x := by
    simp

def blockEdgeEquiv (p l : ℕ) (hp : 0<p) [NeZero l] [NeZero (p*l)] :
    GridContraction.Grid (p*l) × Fin 2 ≃ GridContraction.Grid l × ResidueTree.ResidueEdges p :=
  (Equiv.prodCongr (blockVertexEquiv p l hp) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)

def splitTriple (T C F : Type) :
    FreeAbelianGroup ((T ⊕ C) ⊕ F) ≃+
      FreeAbelianGroup T × FreeAbelianGroup C × FreeAbelianGroup F := by
  let e : (FreeAbelianGroup T × FreeAbelianGroup C) × FreeAbelianGroup F ≃+
      FreeAbelianGroup T × FreeAbelianGroup C × FreeAbelianGroup F := AddEquiv.prodAssoc
  exact ((splitSum (T ⊕ C) F).trans
    ((splitSum T C).prodCongr (AddEquiv.refl (FreeAbelianGroup F)))).trans e

@[simp] theorem splitTriple_inv_left {T C F : Type} (t : T) :
    (splitTriple T C F).symm (FreeAbelianGroup.of t,0,0) =
      FreeAbelianGroup.of (Sum.inl (Sum.inl t)) := by
  change joinSumHom (T ⊕ C) F (joinSumHom T C (FreeAbelianGroup.of t,0),0) = _
  simp [joinSumHom,FreeAbelianGroup.map_of_apply]

@[simp] theorem splitTriple_inv_middle {T C F : Type} (c : C) :
    (splitTriple T C F).symm (0,FreeAbelianGroup.of c,0) =
      FreeAbelianGroup.of (Sum.inl (Sum.inr c)) := by
  change joinSumHom (T ⊕ C) F (joinSumHom T C (0,FreeAbelianGroup.of c),0) = _
  simp [joinSumHom,FreeAbelianGroup.map_of_apply]

@[simp] theorem splitTriple_inv_right {T C F : Type} (f : F) :
    (splitTriple T C F).symm (0,0,FreeAbelianGroup.of f) =
      FreeAbelianGroup.of (Sum.inr f) := by
  change joinSumHom (T ⊕ C) F (joinSumHom T C (0,0),FreeAbelianGroup.of f) = _
  simp [joinSumHom,FreeAbelianGroup.map_of_apply]

noncomputable def edgeIndexEquiv (p l : ℕ) (hp : 0<p)
    [NeZero p] [NeZero l] [NeZero (p*l)] :
    GridContraction.Grid (p*l) × Fin 2 ≃
      ((GridContraction.Grid l × ResidueTree.TreeIndex p) ⊕ (GridContraction.Grid l × Fin 2)) ⊕
      (GridContraction.Grid l × ResidueTree.ExtraEdge p) := by
  let Q := GridContraction.Grid l
  let T := Q × ResidueTree.TreeIndex p
  let C := Q × Fin 2
  let F := Q × ResidueTree.ExtraEdge p
  let e1 : GridContraction.Grid (p*l) × Fin 2 ≃ Q × ResidueTree.ResidueEdges p :=
    blockEdgeEquiv p l hp
  let e2 : Q × ResidueTree.ResidueEdges p ≃ Q × ((ResidueTree.TreeIndex p ⊕ Fin 2) ⊕ ResidueTree.ExtraEdge p) :=
    Equiv.prodCongr (Equiv.refl _) (ResidueTree.edgePartition p).symm
  let e3 : Q × ((ResidueTree.TreeIndex p ⊕ Fin 2) ⊕ ResidueTree.ExtraEdge p) ≃ (T ⊕ C) ⊕ F :=
    (Equiv.prodSumDistrib _ _ _).trans (Equiv.sumCongr (Equiv.prodSumDistrib _ _ _) (Equiv.refl _))
  exact (e1.trans e2).trans e3

/-- Partition the fine edge chain module using the actual residue tree,
the two distinguished wraps, and the residual edge basis. -/
noncomputable def edgeChainCoordinates (p l : ℕ) (hp : 0<p)
    [NeZero p] [NeZero l] [NeZero (p*l)] :
    Edges (GridContraction.Grid (p*l)) 2 ≃+
      ResidueTree.TreeChains (GridContraction.Grid l) ((0,0) : ResidueTree.Vertices p) ×
        Edges (GridContraction.Grid l) 2 ×
          FreeAbelianGroup (GridContraction.Grid l × ResidueTree.ExtraEdge p) :=
  (relabel (edgeIndexEquiv p l hp)).trans (splitTriple _ _ _)

theorem edgeIndexEquiv_inv_tree (p l : ℕ) (hp : 0<p)
    [NeZero p] [NeZero l] [NeZero (p*l)]
    (q : GridContraction.Grid l) (v : ResidueTree.TreeIndex p) :
    (edgeIndexEquiv p l hp).symm (Sum.inl (Sum.inl (q,v))) =
      ((blockVertexEquiv p l hp).symm (q,(ResidueTree.treeEdge p v).1),
        (ResidueTree.treeEdge p v).2) := by
  rfl

theorem edgeIndexEquiv_inv_wrap (p l : ℕ) (hp : 0<p)
    [NeZero p] [NeZero l] [NeZero (p*l)]
    (q : GridContraction.Grid l) (i : Fin 2) :
    (edgeIndexEquiv p l hp).symm (Sum.inl (Sum.inr (q,i))) =
      ((blockVertexEquiv p l hp).symm (q,(ResidueTree.distinguishedWrap p i).1),i) := by
  rfl

theorem edgeChainCoordinates_inv_tree (p l : ℕ) (hp : 0<p)
    [NeZero p] [NeZero l] [NeZero (p*l)]
    (q : GridContraction.Grid l) (v : ResidueTree.TreeIndex p) :
    (edgeChainCoordinates p l hp).symm (FreeAbelianGroup.of (q,v),0,0) =
      FreeAbelianGroup.of ((blockVertexEquiv p l hp).symm
        (q,(ResidueTree.treeEdge p v).1),(ResidueTree.treeEdge p v).2) := by
  change FreeAbelianGroup.map (edgeIndexEquiv p l hp).symm
    ((splitTriple _ _ _).symm (FreeAbelianGroup.of (q,v),0,0)) = _
  rw [splitTriple_inv_left,FreeAbelianGroup.map_of_apply,edgeIndexEquiv_inv_tree]

theorem edgeChainCoordinates_inv_wrap (p l : ℕ) (hp : 0<p)
    [NeZero p] [NeZero l] [NeZero (p*l)]
    (q : GridContraction.Grid l) (i : Fin 2) :
    (edgeChainCoordinates p l hp).symm (0,FreeAbelianGroup.of (q,i),0) =
      FreeAbelianGroup.of ((blockVertexEquiv p l hp).symm
        (q,(ResidueTree.distinguishedWrap p i).1),i) := by
  change FreeAbelianGroup.map (edgeIndexEquiv p l hp).symm
    ((splitTriple _ _ _).symm (0,FreeAbelianGroup.of (q,i),0)) = _
  rw [splitTriple_inv_middle,FreeAbelianGroup.map_of_apply,edgeIndexEquiv_inv_wrap]

theorem edgeIndexEquiv_inv_extra (p l : ℕ) (hp : 0<p)
    [NeZero p] [NeZero l] [NeZero (p*l)]
    (q : GridContraction.Grid l) (v : ResidueTree.ExtraEdge p) :
    (edgeIndexEquiv p l hp).symm (Sum.inr (q,v)) =
      ((blockVertexEquiv p l hp).symm (q,v.val.1),v.val.2) := by
  rfl

theorem edgeChainCoordinates_inv_extra (p l : ℕ) (hp : 0<p)
    [NeZero p] [NeZero l] [NeZero (p*l)]
    (q : GridContraction.Grid l) (v : ResidueTree.ExtraEdge p) :
    (edgeChainCoordinates p l hp).symm (0,0,FreeAbelianGroup.of (q,v)) =
      FreeAbelianGroup.of ((blockVertexEquiv p l hp).symm (q,v.val.1),v.val.2) := by
  change FreeAbelianGroup.map (edgeIndexEquiv p l hp).symm
    ((splitTriple _ _ _).symm (0,0,FreeAbelianGroup.of (q,v))) = _
  rw [splitTriple_inv_right,FreeAbelianGroup.map_of_apply,edgeIndexEquiv_inv_extra]

end ChainCoordinates
end BurnsideRankTwo
