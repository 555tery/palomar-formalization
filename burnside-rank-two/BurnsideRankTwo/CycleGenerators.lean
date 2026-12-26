module

import BurnsideRankTwo.GraphBoundary
import Mathlib.Tactic.Abel

namespace BurnsideRankTwo

open OMA.S_mo_485088
open scoped BigOperators

variable {D : Type} [Group D] {d : ℕ}

def cycleProjection (p : Words d →* D) (s : D → Words d) : Edges D d →+ Edges D d :=
  AddMonoidHom.id _ - (sectionLift p s).comp (edgeBoundary p)

def loopSpan (p : Words d →* D) (s : D → Words d) : AddSubgroup (Edges D d) :=
  AddSubgroup.closure (Set.range fun z : D × Fin d => (trace p (loop p s z.1 z.2)).cost 1)

theorem projection_generator (p : Words d →* D) (s : D → Words d)
    (hs : ∀ a, p (s a) = a) (a : D) (i : Fin d) :
    cycleProjection p s (FreeAbelianGroup.of (a, i)) =
      (trace p (loop p s a i)).cost 1 := by
  have h := cloop p (AddMonoidHom.id (Edges D d)) s hs 1 a i
  rw [cgen] at h
  simp only [C, AddMonoidHom.id_apply, one_mul] at h
  change FreeAbelianGroup.of (a, i) -
    sectionLift p s (edgeBoundary p (FreeAbelianGroup.of (a, i))) = _
  rw [edgeBoundary, FreeAbelianGroup.lift_apply_of, map_sub]
  simp only [sectionLift, FreeAbelianGroup.lift_apply_of]
  rw [h]
  abel

theorem projection_mem_loopSpan (p : Words d →* D) (s : D → Words d)
    (hs : ∀ a, p (s a) = a) (e : Edges D d) :
    cycleProjection p s e ∈ loopSpan p s := by
  induction e using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
  | of z =>
    obtain ⟨a, i⟩ := z
    rw [projection_generator p s hs]
    exact AddSubgroup.subset_closure ⟨(a,i), rfl⟩
  | neg z hz =>
    rw [map_neg]
    exact (loopSpan p s).neg_mem hz
  | add x y hx hy =>
    rw [map_add]
    exact (loopSpan p s).add_mem hx hy

theorem cycles_generated_by_loops (p : Words d →* D) (s : D → Words d)
    (hs : ∀ a, p (s a) = a) :
    (edgeBoundary p).ker = loopSpan p s := by
  apply le_antisymm
  · intro e he
    have hfix : cycleProjection p s e = e := by
      change e - sectionLift p s (edgeBoundary p e) = e
      have hz : edgeBoundary p e = 0 := he
      rw [hz, map_zero, sub_zero]
    rw [← hfix]
    exact projection_mem_loopSpan p s hs e
  · rw [loopSpan, AddSubgroup.closure_le]
    rintro _ ⟨⟨a, i⟩, rfl⟩
    exact loop_boundary p s hs 1 a i

def shiftEdges (t : D) : Edges D d →+ Edges D d :=
  FreeAbelianGroup.lift fun z => FreeAbelianGroup.of (t * z.1, z.2)

theorem shift_trace (p : Words d →* D) (t a : D) (w : Words d) :
    shiftEdges t ((trace p w).cost a) = (trace p w).cost (t * a) := by
  let T := fun b v => C p (shiftEdges t) b v -
    C p (AddMonoidHom.id (Edges D d)) (t * b) v
  apply sub_eq_zero.mp
  apply extend p T _ _ w a
  · intro b u v
    simp only [T, cmul, mul_assoc]
    abel
  · intro b i
    simp [T, cgen, shiftEdges, FreeAbelianGroup.lift_apply_of]

def translatedNorm (t g : D) (n : ℕ) : Edges D d →+ Edges D d :=
  ∑ j ∈ Finset.range n, shiftEdges (t * g ^ j)

theorem norm_loop_row (p : Words d →* D) (s : D → Words d)
    (n : ℕ) (t g b : D) (i : Fin d) :
    translatedNorm t g n ((trace p (loop p s b i)).cost 1) =
      ∑ j ∈ Finset.range n, (trace p (loop p s b i)).cost (t * g ^ j) := by
  simp only [translatedNorm, AddMonoidHom.sum_apply, shift_trace, mul_one]

end BurnsideRankTwo
