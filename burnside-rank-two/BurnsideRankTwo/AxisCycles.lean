module

public import BurnsideRankTwo.AnalyticPresentation
public import BurnsideRankTwo.PowerRows

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088
open scoped BigOperators

noncomputable def axisTotal (n : ℕ) (i : Fin 2) : Edges (Binary.A n) 2 :=
  ∑ r ∈ Finset.range n, ∑ s ∈ Finset.range n,
    FreeAbelianGroup.of (Binary.pos n r s,i)

theorem generator_trace {D : Type} [Group D] {d : ℕ} (p : Words d →* D) (a : D) (i : Fin d) :
    (trace p (FreeGroup.of i)).cost a = FreeAbelianGroup.of (a,i) := by
  change C p (AddMonoidHom.id _) a (FreeGroup.of i) = _
  rw [cgen] <;> rfl

theorem axisTotal_mem_cycleRelations (n : ℕ) [NeZero n] (i : Fin 2) :
    axisTotal n i ∈ cycleRelations (Binary.P n) Binary.secW n := by
  classical
  fin_cases i
  · unfold axisTotal
    rw [Finset.sum_comm]
    apply AddSubgroup.sum_mem
    intro s _
    have ht := all_power_rows_mem (Binary.P n) Binary.secW Binary.sec_proj n
      Binary.x (Binary.Y n ^ s)
    have he : (trace (Binary.P n) (Binary.x^n)).cost (Binary.Y n^s) =
        ∑ r ∈ Finset.range n, FreeAbelianGroup.of (Binary.pos n r s,(0 : Fin 2)) := by
      rw [power_trace_as_norm, translatedNorm_sum_apply, generator_trace]
      apply Finset.sum_congr rfl
      intro r _
      rw [shiftEdges, FreeAbelianGroup.lift_apply_of]
      simp [Binary.pos, mul_comm]
    rw [he] at ht
    exact ht
  · unfold axisTotal
    apply AddSubgroup.sum_mem
    intro r _
    have ht := all_power_rows_mem (Binary.P n) Binary.secW Binary.sec_proj n
      Binary.y (Binary.X n ^ r)
    have he : (trace (Binary.P n) (Binary.y^n)).cost (Binary.X n^r) =
        ∑ s ∈ Finset.range n, FreeAbelianGroup.of (Binary.pos n r s,(1 : Fin 2)) := by
      rw [power_trace_as_norm, translatedNorm_sum_apply, generator_trace]
      apply Finset.sum_congr rfl
      intro s _
      rw [shiftEdges, FreeAbelianGroup.lift_apply_of]
      simp [Binary.pos]
    rw [he] at ht
    exact ht

theorem axisTotal_mem_analyticRelationLattice (n : ℕ) [NeZero n] (i : Fin 2) :
    axisTotal n i ∈ analyticRelationLattice n := by
  change axisTotal n i ∈ AddSubgroup.closure _
  rw [← cycleRelations_eq_allNormCycles (Binary.P n) Binary.secW Binary.sec_proj n]
  exact axisTotal_mem_cycleRelations n i

end BurnsideRankTwo
