module

public import BurnsideRankTwo.GraphBoundary
public import Mathlib

@[expose] public section

namespace BurnsideRankTwo
namespace ResidueTree

variable {Q V : Type} 

/-- Edges of a rooted forest: one parent edge for every non-root residue
in each coarse cell. -/
abbrev TreeChains (Q : Type) (root : V) :=
  FreeAbelianGroup (Q × {v : V // v ≠ root})

noncomputable def deletedVertex (root : V) (q : Q) (v : V) : TreeChains Q root := by
  classical
  exact if h : v = root then 0 else FreeAbelianGroup.of (q,⟨v,h⟩)

noncomputable def treeBoundary (root : V) (parent : V → V) :
    TreeChains Q root →+ TreeChains Q root :=
  FreeAbelianGroup.lift fun z =>
    deletedVertex root z.1 z.2.val - deletedVertex root z.1 (parent z.2.val)

/-- The path from a root to a residue along parent edges. The decreasing
rank condition makes this a terminating finite integral sum. -/
noncomputable def treePath (root : V) (parent : V → V) (rank : V → ℕ)
    (hrank : ∀ v, v ≠ root → rank (parent v) < rank v)
    (q : Q) (v : V) : TreeChains Q root := by
  classical
  exact if h : v = root then 0
    else treePath root parent rank hrank q (parent v) + FreeAbelianGroup.of (q,⟨v,h⟩)
termination_by rank v
decreasing_by exact hrank v h

theorem treeBoundary_path (root : V) (parent : V → V) (rank : V → ℕ)
    (hrank : ∀ v, v ≠ root → rank (parent v) < rank v)
    (q : Q) (v : V) :
    treeBoundary root parent (treePath root parent rank hrank q v) =
      deletedVertex root q v := by
  classical
  by_cases hv : v = root
  · subst v
    rw [treePath, dif_pos rfl, map_zero, deletedVertex, dif_pos rfl]
  · rw [treePath, dif_neg hv, map_add,
      treeBoundary_path root parent rank hrank q (parent v),
      treeBoundary, FreeAbelianGroup.lift_apply_of]
    change deletedVertex root q (parent v) +
      (deletedVertex root q v - deletedVertex root q (parent v)) = deletedVertex root q v
    abel
termination_by rank v
decreasing_by exact hrank v hv

noncomputable def treeLift (root : V) (parent : V → V) (rank : V → ℕ)
    (hrank : ∀ v, v ≠ root → rank (parent v) < rank v) :
    TreeChains Q root →+ TreeChains Q root :=
  FreeAbelianGroup.lift fun z => treePath root parent rank hrank z.1 z.2.val

theorem treeLift_deleted (root : V) (parent : V → V) (rank : V → ℕ)
    (hrank : ∀ v, v ≠ root → rank (parent v) < rank v) (q : Q) (v : V) :
    treeLift root parent rank hrank (deletedVertex root q v) =
      treePath root parent rank hrank q v := by
  classical
  by_cases hv : v = root
  · subst v
    rw [deletedVertex, dif_pos rfl, map_zero, treePath, dif_pos rfl]
  · rw [deletedVertex, dif_neg hv, treeLift, FreeAbelianGroup.lift_apply_of]

theorem treeLift_boundary (root : V) (parent : V → V) (rank : V → ℕ)
    (hrank : ∀ v, v ≠ root → rank (parent v) < rank v)
    (z : TreeChains Q root) :
    treeLift root parent rank hrank (treeBoundary root parent z) = z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of a =>
    obtain ⟨q,v⟩ := a
    rw [treeBoundary, FreeAbelianGroup.lift_apply_of, map_sub,
      treeLift_deleted, treeLift_deleted]
    rw [treePath, dif_neg v.property, add_sub_cancel_left]
  | neg z hz => simp only [map_neg, hz]
  | add z t hz ht => simp only [map_add, hz, ht]

theorem treeBoundary_lift (root : V) (parent : V → V) (rank : V → ℕ)
    (hrank : ∀ v, v ≠ root → rank (parent v) < rank v)
    (z : TreeChains Q root) :
    treeBoundary root parent (treeLift root parent rank hrank z) = z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of a =>
    obtain ⟨q,v⟩ := a
    rw [treeLift, FreeAbelianGroup.lift_apply_of, treeBoundary_path,
      deletedVertex, dif_neg v.property]
  | neg z hz => simp only [map_neg, hz]
  | add z t hz ht => simp only [map_add, hz, ht]

/-- Root-deleted incidence matrix of the forest is unimodular, with the
explicit integral inverse given by parent-path sums. -/
noncomputable def treeBoundaryEquiv (root : V) (parent : V → V) (rank : V → ℕ)
    (hrank : ∀ v, v ≠ root → rank (parent v) < rank v) :
    TreeChains Q root ≃+ TreeChains Q root where
  toFun := treeBoundary root parent
  invFun := treeLift root parent rank hrank
  left_inv := treeLift_boundary root parent rank hrank
  right_inv := treeBoundary_lift root parent rank hrank
  map_add' := map_add _

/-- Standard p×p residue tree: horizontal edges in every row, and vertical
edges in the first column. Use child-indexed orientation. -/
def gridParent (p : ℕ) [NeZero p] (v : Fin p × Fin p) : Fin p × Fin p :=
  if v.1.val = 0 then (0, ⟨v.2.val-1, lt_of_le_of_lt (Nat.sub_le _ _) v.2.isLt⟩)
  else (⟨v.1.val-1, lt_of_le_of_lt (Nat.sub_le _ _) v.1.isLt⟩,v.2)

def gridRank (p : ℕ) (v : Fin p × Fin p) : ℕ := v.1.val+v.2.val

theorem gridParent_decreases (p : ℕ) [NeZero p]
    (v : Fin p × Fin p) (hv : v ≠ (0,0)) :
    gridRank p (gridParent p v) < gridRank p v := by
  unfold gridParent
  by_cases h : v.1.val = 0
  · rw [if_pos h]
    have h2 : v.2.val ≠ 0 := by
      intro he
      apply hv
      apply Prod.ext
      · apply Fin.ext
        exact h
      · apply Fin.ext
        exact he
    simp only [gridRank, Fin.val_zero]
    omega
  · rw [if_neg h]
    simp only [gridRank]
    omega

noncomputable def gridBoundaryEquiv (Q : Type) (p : ℕ) [NeZero p] :
    TreeChains Q ((0,0) : Fin p × Fin p) ≃+
      TreeChains Q ((0,0) : Fin p × Fin p) :=
  treeBoundaryEquiv _ (gridParent p) (gridRank p) (gridParent_decreases p)

end ResidueTree
end BurnsideRankTwo
