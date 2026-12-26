module

public import BurnsideRankTwo.ResidueTree

@[expose] public section

namespace BurnsideRankTwo
namespace ResidueTree

abbrev Vertices (p : ℕ) := Fin p × Fin p
abbrev ResidueEdges (p : ℕ) := Vertices p × Fin 2
abbrev TreeIndex (p : ℕ) [NeZero p] := {v : Vertices p // v ≠ (0,0)}

def treeEdge (p : ℕ) [NeZero p] (v : TreeIndex p) : ResidueEdges p :=
  (gridParent p v.val, if v.val.1.val=0 then 1 else 0)

theorem nonroot_second_nonzero (p : ℕ) [NeZero p] (v : TreeIndex p)
    (h : v.val.1.val=0) : v.val.2.val ≠ 0 := by
  intro h2
  apply v.property
  exact Prod.ext (Fin.ext h) (Fin.ext h2)

theorem treeEdge_injective (p : ℕ) [NeZero p] : Function.Injective (treeEdge p) := by
  intro v w h
  have h1 := congrArg (fun e : ResidueEdges p => e.1.1.val) h
  have h2 := congrArg (fun e : ResidueEdges p => e.1.2.val) h
  have h3 := congrArg Prod.snd h
  by_cases hv : v.val.1.val=0 <;> by_cases hw : w.val.1.val=0
  · have hv2 := nonroot_second_nonzero p v hv
    have hw2 := nonroot_second_nonzero p w hw
    simp [treeEdge,gridParent,hv,hw] at h2
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.ext (hv.trans hw.symm)
    · apply Fin.ext
      omega
  · simp [treeEdge,hv,hw] at h3
  · simp [treeEdge,hv,hw] at h3
  · simp [treeEdge,gridParent,hv,hw] at h1 h2
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      omega
    · exact Fin.ext h2

def lastResidue (p : ℕ) [NeZero p] : Fin p :=
  ⟨p-1, by have := NeZero.pos p; omega⟩

def distinguishedWrap (p : ℕ) [NeZero p] (i : Fin 2) : ResidueEdges p :=
  (if i=0 then (lastResidue p,0) else (0,lastResidue p),i)

theorem distinguishedWrap_injective (p : ℕ) [NeZero p] :
    Function.Injective (distinguishedWrap p) := by
  intro i j h
  exact congrArg Prod.snd h

theorem treeEdge_ne_distinguishedWrap (p : ℕ) [NeZero p] (v : TreeIndex p) (i : Fin 2) :
    treeEdge p v ≠ distinguishedWrap p i := by
  intro he
  have h1 := congrArg (fun e : ResidueEdges p => e.1.1.val) he
  have h2 := congrArg (fun e : ResidueEdges p => e.1.2.val) he
  have h3 := congrArg Prod.snd he
  have hi : i=0 ∨ i=1 := by
    by_cases h : i=0
    · exact Or.inl h
    · right
      have hv : i.val ≠ 0 := fun hv => h (Fin.ext hv)
      apply Fin.ext
      omega
  rcases hi with rfl|rfl
  · by_cases hv : v.val.1.val=0
    · simp [treeEdge,hv,distinguishedWrap] at h3
    · simp [treeEdge,gridParent,distinguishedWrap,lastResidue,hv] at h1
      have := v.val.1.isLt
      have := NeZero.pos p
      omega
  · by_cases hv : v.val.1.val=0
    · change (gridParent p v.val).2.val = (distinguishedWrap p 1).1.2.val at h2
      rw [gridParent,if_pos hv,distinguishedWrap,if_neg (by decide : (1 : Fin 2) ≠ 0)] at h2
      change v.val.2.val-1 = p-1 at h2
      have hv2 := v.val.2.isLt
      have hy := nonroot_second_nonzero p v hv
      have hp := NeZero.pos p
      omega
    · simp [treeEdge,hv,distinguishedWrap] at h3

def chosenEdge (p : ℕ) [NeZero p] :
    TreeIndex p ⊕ Fin 2 → ResidueEdges p :=
  Sum.elim (treeEdge p) (distinguishedWrap p)

theorem chosenEdge_injective (p : ℕ) [NeZero p] : Function.Injective (chosenEdge p) := by
  intro x y he
  rcases x with x|x <;> rcases y with y|y
  · exact congrArg Sum.inl (treeEdge_injective p he)
  · exact False.elim (treeEdge_ne_distinguishedWrap p x y he)
  · exact False.elim (treeEdge_ne_distinguishedWrap p y x he.symm)
  · exact congrArg Sum.inr (distinguishedWrap_injective p he)

abbrev ExtraEdge (p : ℕ) [NeZero p] := (Set.range (chosenEdge p))ᶜ

noncomputable def edgePartition (p : ℕ) [NeZero p] :
    (TreeIndex p ⊕ Fin 2) ⊕ ExtraEdge p ≃ ResidueEdges p := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective (chosenEdge p) (chosenEdge_injective p))
    (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range (chosenEdge p)))

theorem card_treeIndex (p : ℕ) [NeZero p] : Nat.card (TreeIndex p) = p*p-1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun v : Vertices p => v=(0,0)),
    Fintype.card_subtype_eq, Fintype.card_prod, Fintype.card_fin]

/-- Exactly p²−1 residual edge variables remain after the residue tree
and the two distinguished coarse wrap edges are selected. -/
theorem card_extraEdge (p : ℕ) [NeZero p] : Nat.card (ExtraEdge p) = p*p-1 := by
  have he := Nat.card_congr (edgePartition p)
  simp only [Nat.card_sum,card_treeIndex,Nat.card_prod,Nat.card_fin] at he
  have hp := NeZero.pos p
  have hpos : 0 < p*p := Nat.mul_pos hp hp
  omega

end ResidueTree
end BurnsideRankTwo
