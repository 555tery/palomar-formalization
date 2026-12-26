module

public import BurnsideRankTwo.ChainCoordinates

@[expose] public section

namespace BurnsideRankTwo
namespace ChainCoordinates

variable {Q V : Type}

noncomputable def rootPartition (root : V) :
    Q × V ≃ (Q × {v : V // v ≠ root}) ⊕ Q := by
  classical
  exact {
    toFun := fun x => if h : x.2=root then Sum.inr x.1 else Sum.inl (x.1,⟨x.2,h⟩)
    invFun := fun x => match x with | Sum.inl y => (y.1,y.2.val) | Sum.inr q => (q,root)
    left_inv := by
      intro x
      by_cases h : x.2=root
      · simp [h]
        exact Prod.ext rfl h.symm
      · simp [h]
    right_inv := by
      intro x
      rcases x with x|x
      · simp [x.2.property]
      · simp }

/-- The root coordinate becomes the sum of all the vertex coefficients
in its coarse cell. Non-root coordinates are literally unchanged. -/
def vertexShear (root : V) :
    (ResidueTree.TreeChains Q root × FreeAbelianGroup Q) ≃+
      (ResidueTree.TreeChains Q root × FreeAbelianGroup Q) where
  toFun x := (x.1,x.2+FreeAbelianGroup.map Prod.fst x.1)
  invFun x := (x.1,x.2-FreeAbelianGroup.map Prod.fst x.1)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by
    rcases x with ⟨x,z⟩
    rcases y with ⟨y,w⟩
    change (x+y,z+w+FreeAbelianGroup.map Prod.fst (x+y)) =
      (x+y,z+FreeAbelianGroup.map Prod.fst x+(w+FreeAbelianGroup.map Prod.fst y))
    rw [map_add]
    congr 1 <;> abel

noncomputable def vertexCoordinates (root : V) :
    FreeAbelianGroup (Q × V) ≃+
      (ResidueTree.TreeChains Q root × FreeAbelianGroup Q) :=
  ((relabel (rootPartition root)).trans (splitSum _ _)).trans (vertexShear root)

theorem vertexCoordinates_basis (root : V) (q : Q) (v : V) :
    vertexCoordinates root (FreeAbelianGroup.of (q,v)) =
      (ResidueTree.deletedVertex root q v,FreeAbelianGroup.of q) := by
  classical
  by_cases hv : v=root
  · subst v
    change vertexShear root
      (splitSum _ _ (FreeAbelianGroup.map (rootPartition root) (FreeAbelianGroup.of (q,root)))) = _
    rw [FreeAbelianGroup.map_of_apply]
    have he : rootPartition root (q,root) = Sum.inr q := by simp [rootPartition]
    rw [he]
    change vertexShear root (splitSumHom _ _ (FreeAbelianGroup.of (Sum.inr q))) = _
    rw [splitSumHom, FreeAbelianGroup.lift_apply_of]
    simp [vertexShear,ResidueTree.deletedVertex]
  · change vertexShear root
      (splitSum _ _ (FreeAbelianGroup.map (rootPartition root) (FreeAbelianGroup.of (q,v)))) = _
    rw [FreeAbelianGroup.map_of_apply]
    have he : rootPartition root (q,v) = Sum.inl (q,⟨v,hv⟩) := by simp [rootPartition,hv]
    rw [he]
    change vertexShear root (splitSumHom _ _ (FreeAbelianGroup.of (Sum.inl (q,⟨v,hv⟩)))) = _
    rw [splitSumHom, FreeAbelianGroup.lift_apply_of]
    simp [vertexShear,ResidueTree.deletedVertex,hv,FreeAbelianGroup.map_of_apply]

noncomputable def vertexChainCoordinates (p l : ℕ) (hp : 0<p)
    [NeZero p] [NeZero l] [NeZero (p*l)] :
    FreeAbelianGroup (GridContraction.Grid (p*l)) ≃+
      (ResidueTree.TreeChains (GridContraction.Grid l) ((0,0) : ResidueTree.Vertices p) ×
        FreeAbelianGroup (GridContraction.Grid l)) :=
  (relabel (blockVertexEquiv p l hp)).trans (vertexCoordinates _)

end ChainCoordinates
end BurnsideRankTwo
