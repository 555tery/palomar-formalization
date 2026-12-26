module

import BurnsideRankTwo.Pessolano.General
import Mathlib.Tactic.Abel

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

end BurnsideRankTwo
