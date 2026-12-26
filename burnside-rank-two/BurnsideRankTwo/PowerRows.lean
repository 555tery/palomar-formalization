module

public import BurnsideRankTwo.CycleGenerators

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088
open scoped BigOperators

variable {D : Type} [Group D] {d : ℕ}

theorem translatedNorm_sum_apply (t g : D) (n : ℕ) (e : Edges D d) :
    translatedNorm t g n e = ∑ j ∈ Finset.range n, shiftEdges (t*g^j) e := by
  induction n with
  | zero => simp [translatedNorm]
  | succ n ih =>
    unfold translatedNorm at ih ⊢
    simp only [Finset.sum_range_succ, AddMonoidHom.add_apply, ih]

theorem power_trace_as_norm (p : Words d →* D) (w : Words d) (n : ℕ) (t : D) :
    (trace p (w^n)).cost t = translatedNorm t (p w) n ((trace p w).cost 1) := by
  change C p (AddMonoidHom.id (Edges D d)) t (w^n) = _
  rw [cpow]
  simp [C, translatedNorm_sum_apply, shift_trace]

theorem power_trace_difference (p : Words d →* D) (u w : Words d)
    (h : p u = p w) (n : ℕ) (t : D) :
    (trace p (u^n)).cost t - (trace p (w^n)).cost t =
      translatedNorm t (p u) n ((trace p u).cost 1 - (trace p w).cost 1) := by
  rw [power_trace_as_norm, power_trace_as_norm, ← h, map_sub]

theorem trace_difference_cycle (p : Words d →* D) (u w : Words d)
    (h : p u = p w) :
    (trace p u).cost 1 - (trace p w).cost 1 ∈ (edgeBoundary p).ker := by
  change edgeBoundary p ((trace p u).cost 1 - (trace p w).cost 1) = 0
  rw [map_sub]
  change C p (edgeBoundary p) 1 u - C p (edgeBoundary p) 1 w = 0
  rw [trace_boundary, trace_boundary, h, sub_self]

theorem all_power_rows_mem (p : Words d →* D) (s : D → Words d)
    (hs : ∀ a, p (s a) = a) (n : ℕ) (w : Words d) (t : D) :
    (trace p (w^n)).cost t ∈ cycleRelations p s n := by
  let c := (trace p w).cost 1 - (trace p (s (p w))).cost 1
  have hc : c ∈ (edgeBoundary p).ker := by
    change edgeBoundary p c = 0
    unfold c
    rw [map_sub]
    change C p (edgeBoundary p) 1 w - C p (edgeBoundary p) 1 (s (p w)) = 0
    rw [trace_boundary, trace_boundary, hs, sub_self]
  have hn := norm_mem_cycleRelations p s hs n t (p w) c hc
  have hp : (trace p (s (p w)^n)).cost t ∈ cycleRelations p s n :=
    AddSubgroup.subset_closure (Or.inl ⟨(t,p w),rfl⟩)
  have he : (trace p (w^n)).cost t =
      (trace p (s (p w)^n)).cost t + translatedNorm t (p w) n c := by
    rw [power_trace_as_norm, power_trace_as_norm, hs]
    unfold c
    rw [map_sub]
    abel
  rw [he]
  exact (cycleRelations p s n).add_mem hp hn

theorem cycleRelations_eq_power_norm_span (p : Words d →* D) (s : D → Words d)
    (hs : ∀ a, p (s a) = a) (n : ℕ) :
    cycleRelations p s n =
      AddSubgroup.closure
        (Set.range (fun z : D × Words d => (trace p (z.2^n)).cost z.1) ∪
          allNormCycles p n) := by
  apply le_antisymm
  · rw [cycleRelations_eq_allNormCycles p s hs n, AddSubgroup.closure_le]
    rintro _ (⟨⟨t,g⟩,rfl⟩ | he)
    · exact AddSubgroup.subset_closure (Or.inl ⟨(t,s g),rfl⟩)
    · exact AddSubgroup.subset_closure (Or.inr he)
  · rw [AddSubgroup.closure_le]
    rintro _ (⟨⟨t,w⟩,rfl⟩ | ⟨t,g,c,hc,rfl⟩)
    · exact all_power_rows_mem p s hs n w t
    · exact norm_mem_cycleRelations p s hs n t g c hc

end BurnsideRankTwo
