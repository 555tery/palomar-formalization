module

public import BurnsideRankTwo.FiberTraceTransfer

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088
open scoped BigOperators

/-- Compatibility of the group covering with signed array coordinates. -/
theorem coverTransfer_array_basis_x (n m : ℕ) [NeZero n] [NeZero m]
    [Fintype (Binary.A n)] [DecidableEq (Binary.A m)] (φ : Binary.A n →* Binary.A m)
    (π : (ZMod n × ZMod n) → (ZMod m × ZMod m))
    (hπ : ∀ a, π (binaryNegGrid n a) = binaryNegGrid m (φ a))
    (b : Binary.A m) :
    binaryEdgeArray n (coverTransfer φ (FreeAbelianGroup.of (b,(0 : Fin 2)))) =
      gridEdgePullback π (binaryEdgeArray m (FreeAbelianGroup.of (b,(0 : Fin 2)))) := by
  classical
  rw [coverTransfer, FreeAbelianGroup.lift_apply_of, map_sum, binaryEdgeArray_basis_x]
  simp only [map_ite, map_zero, binaryEdgeArray_basis_x]
  apply Prod.ext
  · funext x
    simp only [Finset.sum_apply, gridEdgePullback]
    change (∑ a : Binary.A n,
      if φ a = b then intPointDelta (binaryNegGrid n a) x else 0) =
        intPointDelta (binaryNegGrid m b) (π x)
    rw [Finset.sum_eq_single ((binaryNegGrid n).symm x)]
    · have ha : π x = binaryNegGrid m (φ ((binaryNegGrid n).symm x)) := by
        simpa using hπ ((binaryNegGrid n).symm x)
      by_cases hb : φ ((binaryNegGrid n).symm x) = b
      · simp [hb, intPointDelta, ha]
      · have hne : π x ≠ binaryNegGrid m b := by
          rw [ha]
          exact fun he => hb ((binaryNegGrid m).injective he)
        simp [hb, intPointDelta, hne]
    · intro a _ ha
      have hne : x ≠ binaryNegGrid n a := by
        intro he
        apply ha
        apply (binaryNegGrid n).injective
        simpa using he.symm
      by_cases hb : φ a = b <;> simp [hb,intPointDelta,hne]
    · simp
  · funext x
    simp [gridEdgePullback]

#print axioms coverTransfer_array_basis_x

end BurnsideRankTwo
