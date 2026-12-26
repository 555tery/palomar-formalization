module

import BurnsideRankTwo.Pessolano.General
import Mathlib.Tactic.Abel
import BurnsideRankTwo.LatticeIndex

namespace BurnsideRankTwo

open OMA.S_mo_485088

variable {D : Type} [Group D] {d : ℕ}

def edgeBoundary (p : Words d →* D) : Edges D d →+ FreeAbelianGroup D :=
  FreeAbelianGroup.lift fun z =>
    FreeAbelianGroup.of (z.1 * p (FreeGroup.of z.2)) - FreeAbelianGroup.of z.1

theorem trace_boundary (p : Words d →* D) (a : D) (w : Words d) :
    C p (edgeBoundary p) a w =
      FreeAbelianGroup.of (a * p w) - FreeAbelianGroup.of a := by
  let T := fun b v => C p (edgeBoundary p) b v -
    (FreeAbelianGroup.of (b * p v) - FreeAbelianGroup.of b)
  apply sub_eq_zero.mp
  apply extend p T _ _ w a
  · intro b u v
    simp only [T, cmul, map_mul, mul_assoc]
    abel
  · intro b i
    simp [T, cgen, edgeBoundary, FreeAbelianGroup.lift_apply_of]

def augmentationLattice (D : Type) [Group D] : AddSubgroup (FreeAbelianGroup D) :=
  AddSubgroup.closure (Set.range fun a : D => FreeAbelianGroup.of a - FreeAbelianGroup.of (1 : D))

theorem section_boundary (p : Words d →* D) (s : D → Words d)
    (hs : ∀ a, p (s a) = a) (a : D) :
    edgeBoundary p ((trace p (s a)).cost 1) =
      FreeAbelianGroup.of a - FreeAbelianGroup.of (1 : D) := by
  change C p (edgeBoundary p) 1 (s a) = _
  rw [trace_boundary, hs, one_mul]

theorem power_boundary (p : Words d →* D) (n : ℕ)
    (hexp : ∀ g : D, g ^ n = 1) (a : D) (w : Words d) :
    edgeBoundary p ((trace p (w ^ n)).cost a) = 0 := by
  change C p (edgeBoundary p) a (w ^ n) = _
  rw [trace_boundary, map_pow, hexp, mul_one, sub_self]

theorem loop_boundary (p : Words d →* D) (s : D → Words d)
    (hs : ∀ a, p (s a) = a) (a b : D) (i : Fin d) :
    edgeBoundary p ((trace p (loop p s b i)).cost a) = 0 := by
  change C p (edgeBoundary p) a (loop p s b i) = _
  have h : p (loop p s b i) = 1 := by simp [loop, hs]
  rw [trace_boundary, h, mul_one, sub_self]

theorem row_boundary_image (p : Words d →* D) (s : D → Words d)
    (hs : ∀ a, p (s a) = a) (n : ℕ) (hexp : ∀ g : D, g ^ n = 1) :
    (AddSubgroup.closure (rows p s n)).map (edgeBoundary p) = augmentationLattice D := by
  apply le_antisymm
  · rw [AddSubgroup.map_le_iff_le_comap, AddSubgroup.closure_le]
    rintro _ ((⟨a, rfl⟩ | ⟨⟨t, g⟩, rfl⟩) | ⟨⟨t, g, b, i⟩, rfl⟩)
    · change edgeBoundary p ((trace p (s a)).cost 1) ∈ augmentationLattice D
      rw [section_boundary p s hs]
      exact AddSubgroup.subset_closure ⟨a, rfl⟩
    · change edgeBoundary p ((trace p (s g ^ n)).cost t) ∈ augmentationLattice D
      rw [power_boundary p n hexp]
      exact AddSubgroup.zero_mem _
    · change edgeBoundary p (∑ j ∈ Finset.range n,
          (trace p (loop p s b i)).cost (t * g ^ j)) ∈ augmentationLattice D
      rw [map_sum]
      apply AddSubgroup.sum_mem
      intro j _
      rw [loop_boundary p s hs]
      exact AddSubgroup.zero_mem _
  · rw [augmentationLattice, AddSubgroup.closure_le]
    rintro _ ⟨a, rfl⟩
    refine ⟨(trace p (s a)).cost 1, AddSubgroup.subset_closure ?_, ?_⟩
    · exact Or.inl (Or.inl ⟨a, rfl⟩)
    · exact section_boundary p s hs a

theorem boundary_mem_augmentation (p : Words d →* D) (e : Edges D d) :
    edgeBoundary p e ∈ augmentationLattice D := by
  induction e using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
  | of z =>
    rw [edgeBoundary, FreeAbelianGroup.lift_apply_of]
    have h₁ : FreeAbelianGroup.of (z.1 * p (FreeGroup.of z.2)) -
        FreeAbelianGroup.of (1 : D) ∈ augmentationLattice D :=
      AddSubgroup.subset_closure ⟨_, rfl⟩
    have h₂ : FreeAbelianGroup.of z.1 - FreeAbelianGroup.of (1 : D) ∈
        augmentationLattice D :=
      AddSubgroup.subset_closure ⟨_, rfl⟩
    convert (augmentationLattice D).sub_mem h₁ h₂ using 1 <;> abel
  | neg z hz =>
    rw [map_neg]
    exact (augmentationLattice D).neg_mem hz
  | add x y hx hy =>
    rw [map_add]
    exact (augmentationLattice D).add_mem hx hy

theorem rows_sup_cycles (p : Words d →* D) (s : D → Words d)
    (hs : ∀ a, p (s a) = a) (n : ℕ) (hexp : ∀ g : D, g ^ n = 1) :
    AddSubgroup.closure (rows p s n) ⊔ (edgeBoundary p).ker = ⊤ := by
  apply top_unique
  intro e _
  have hb : edgeBoundary p e ∈ (AddSubgroup.closure (rows p s n)).map (edgeBoundary p) := by
    rw [row_boundary_image p s hs n hexp]
    exact boundary_mem_augmentation p e
  obtain ⟨v, hv, heq⟩ := hb
  have hk : e - v ∈ (edgeBoundary p).ker := by
    rw [AddMonoidHom.mem_ker, map_sub, heq, sub_self]
  exact AddSubgroup.mem_sup.mpr ⟨v, hv, e - v, hk, by abel⟩

theorem rows_index_eq_cycle_index (p : Words d →* D) (s : D → Words d)
    (hs : ∀ a, p (s a) = a) (n : ℕ) (hexp : ∀ g : D, g ^ n = 1) :
    (AddSubgroup.closure (rows p s n)).index =
      (AddSubgroup.closure (rows p s n) ⊓ (edgeBoundary p).ker).relIndex
        (edgeBoundary p).ker := by
  rw [split_index, rows_sup_cycles p s hs n hexp, AddSubgroup.index_top, one_mul]

end BurnsideRankTwo
