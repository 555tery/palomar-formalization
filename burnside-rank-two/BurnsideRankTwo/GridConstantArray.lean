module

public import BurnsideRankTwo.EdgeArrayEquiv

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088
open scoped BigOperators

theorem grid_all_delta_sum (n : ℕ) [NeZero n] (v : ZMod n × ZMod n) :
    (∑ r ∈ Finset.range n, ∑ s ∈ Finset.range n,
      intPointDelta (-(r : ZMod n),-(s : ZMod n)) v) = 1 := by
  classical
  rw [Finset.sum_eq_single (-v.1).val]
  · rw [Finset.sum_eq_single (-v.2).val]
    · simp [intPointDelta,ZMod.natCast_zmod_val]
    · intro s hs hne
      unfold intPointDelta
      apply if_neg
      intro he
      have hh := congrArg Prod.snd he
      have hs' : s<n := Finset.mem_range.mp hs
      have hc : (s : ZMod n) = -v.2 := by simpa using congrArg Neg.neg hh.symm
      exact hne ((ZMod.val_natCast_of_lt hs').symm.trans (congrArg ZMod.val hc))
    · intro hn
      exact (hn (Finset.mem_range.mpr (ZMod.val_lt _))).elim
  · intro r hr hne
    apply Finset.sum_eq_zero
    intro s _
    unfold intPointDelta
    apply if_neg
    intro he
    have hh := congrArg Prod.fst he
    have hr' : r<n := Finset.mem_range.mp hr
    have hc : (r : ZMod n) = -v.1 := by simpa using congrArg Neg.neg hh.symm
    exact hne ((ZMod.val_natCast_of_lt hr').symm.trans (congrArg ZMod.val hc))
  · intro hn
    exact (hn (Finset.mem_range.mpr (ZMod.val_lt _))).elim

theorem grid_all_delta_array (n : ℕ) [NeZero n] :
    (∑ r ∈ Finset.range n, ∑ s ∈ Finset.range n,
      intPointDelta (-(r : ZMod n),-(s : ZMod n))) = 1 := by
  funext v
  simp only [Finset.sum_apply,Pi.one_apply]
  exact grid_all_delta_sum n v

theorem binaryNegGrid_pos (n r s : ℕ) [NeZero n] :
    binaryNegGrid n (Binary.pos n r s) = (-(r : ZMod n),-(s : ZMod n)) := by
  change -Binary.xy (Binary.pos n r s) = _
  rw [Binary.xy_pos]
  rfl

theorem grid_all_x_array (n : ℕ) [NeZero n] :
    binaryEdgeArray n (∑ r ∈ Finset.range n, ∑ s ∈ Finset.range n,
      FreeAbelianGroup.of (Binary.pos n r s,(0 : Fin 2))) = (1,0) := by
  simp_rw [map_sum,binaryEdgeArray_basis_x,binaryNegGrid_pos]
  let i : ((ZMod n × ZMod n) → ℤ) →+
      (((ZMod n × ZMod n) → ℤ) × ((ZMod n × ZMod n) → ℤ)) :=
    ⟨⟨fun f => (f,0),rfl⟩,fun _ _ => by simp⟩
  have he : (∑ r ∈ Finset.range n, ∑ s ∈ Finset.range n,
      (intPointDelta (-(r : ZMod n),-(s : ZMod n)),0)) =
      i (∑ r ∈ Finset.range n, ∑ s ∈ Finset.range n,
        intPointDelta (-(r : ZMod n),-(s : ZMod n))) := by
    simp_rw [map_sum]
    rfl
  rw [he,grid_all_delta_array]
  rfl

theorem grid_all_y_array (n : ℕ) [NeZero n] :
    binaryEdgeArray n (∑ r ∈ Finset.range n, ∑ s ∈ Finset.range n,
      FreeAbelianGroup.of (Binary.pos n r s,(1 : Fin 2))) = (0,1) := by
  simp_rw [map_sum,binaryEdgeArray_basis_y,binaryNegGrid_pos]
  let i : ((ZMod n × ZMod n) → ℤ) →+
      (((ZMod n × ZMod n) → ℤ) × ((ZMod n × ZMod n) → ℤ)) :=
    ⟨⟨fun f => (0,f),rfl⟩,fun _ _ => by simp⟩
  have he : (∑ r ∈ Finset.range n, ∑ s ∈ Finset.range n,
      (0,intPointDelta (-(r : ZMod n),-(s : ZMod n)))) =
      i (∑ r ∈ Finset.range n, ∑ s ∈ Finset.range n,
        intPointDelta (-(r : ZMod n),-(s : ZMod n))) := by
    simp_rw [map_sum]
    rfl
  rw [he,grid_all_delta_array]
  rfl

#print axioms grid_all_x_array
#print axioms grid_all_y_array

end BurnsideRankTwo
