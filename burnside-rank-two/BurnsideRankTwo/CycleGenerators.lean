module

public import BurnsideRankTwo.GraphBoundary
public import Mathlib.Tactic.Abel

@[expose] public section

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
  induction n with
  | zero => simp [translatedNorm]
  | succ n ih =>
    unfold translatedNorm at ih ⊢
    simp only [Finset.sum_range_succ, AddMonoidHom.add_apply]
    rw [ih, shift_trace, mul_one]

def allNormCycles (p : Words d →* D) (n : ℕ) : Set (Edges D d) :=
  {e | ∃ t g : D, ∃ c : Edges D d, c ∈ (edgeBoundary p).ker ∧
      e = translatedNorm t g n c}

theorem norm_mem_cycleRelations (p : Words d →* D) (s : D → Words d)
    (hs : ∀ a, p (s a) = a) (n : ℕ) (t g : D)
    (e : Edges D d) (he : e ∈ (edgeBoundary p).ker) :
    translatedNorm t g n e ∈ cycleRelations p s n := by
  have h : loopSpan p s ≤ (cycleRelations p s n).comap (translatedNorm t g n) := by
    rw [loopSpan, AddSubgroup.closure_le]
    rintro _ ⟨⟨b, i⟩, rfl⟩
    change translatedNorm t g n ((trace p (loop p s b i)).cost 1) ∈ cycleRelations p s n
    rw [norm_loop_row]
    exact AddSubgroup.subset_closure (Or.inr ⟨(t,g,b,i), rfl⟩)
  rw [cycles_generated_by_loops p s hs] at he
  exact h he

theorem cycleRelations_eq_allNormCycles (p : Words d →* D) (s : D → Words d)
    (hs : ∀ a, p (s a) = a) (n : ℕ) :
    cycleRelations p s n =
      AddSubgroup.closure
        (Set.range (fun z : D × D => (trace p (s z.2 ^ n)).cost z.1) ∪
          allNormCycles p n) := by
  apply le_antisymm
  · rw [cycleRelations, AddSubgroup.closure_le]
    rintro _ (⟨⟨t, g⟩, rfl⟩ | ⟨⟨t, g, b, i⟩, rfl⟩)
    · exact AddSubgroup.subset_closure (Or.inl ⟨(t,g), rfl⟩)
    · apply AddSubgroup.subset_closure
      right
      refine ⟨t, g, (trace p (loop p s b i)).cost 1, ?_, ?_⟩
      · exact loop_boundary p s hs 1 b i
      · exact (norm_loop_row p s n t g b i).symm
  · rw [AddSubgroup.closure_le]
    rintro _ (⟨⟨t, g⟩, rfl⟩ | ⟨t, g, c, hc, rfl⟩)
    · exact AddSubgroup.subset_closure (Or.inl ⟨(t,g), rfl⟩)
    · exact norm_mem_cycleRelations p s hs n t g c hc

end BurnsideRankTwo
