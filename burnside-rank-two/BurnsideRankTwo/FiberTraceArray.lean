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
  have hh (a : Binary.A n) :
      binaryEdgeArray n (if φ a = b then FreeAbelianGroup.of (a,(0 : Fin 2)) else 0) =
        if φ a = b then (intPointDelta (binaryNegGrid n a),0) else 0 := by
    by_cases h : φ a = b <;> simp [h, binaryEdgeArray_basis_x]
  simp_rw [hh]
  apply Prod.ext
  · funext x
    change (AddMonoidHom.fst _ _) (∑ a : Binary.A n,
      if φ a = b then (intPointDelta (binaryNegGrid n a),0) else 0) x = _
    rw [map_sum]
    simp only [Finset.sum_apply]
    simp only [apply_ite, map_zero, gridEdgePullback]
    have hterm (a : Binary.A n) :
        (if φ a = b then (AddMonoidHom.fst _ _) (intPointDelta (binaryNegGrid n a),0) else 0) x =
          if φ a = b then intPointDelta (binaryNegGrid n a) x else 0 := by
      by_cases h : φ a = b <;> simp [h]
    try simp_rw [hterm]
    try simp only [ite_apply, Pi.zero_apply]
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
    change (AddMonoidHom.snd (ZMod n × ZMod n → ℤ) (ZMod n × ZMod n → ℤ)) (∑ a : Binary.A n,
      if φ a = b then (intPointDelta (binaryNegGrid n a),0) else 0) x = 0
    rw [map_sum]
    simp only [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro a _
    by_cases h : φ a = b <;> simp [h]

theorem coverTransfer_array_basis_y (n m : ℕ) [NeZero n] [NeZero m]
    [Fintype (Binary.A n)] [DecidableEq (Binary.A m)] (φ : Binary.A n →* Binary.A m)
    (π : (ZMod n × ZMod n) → (ZMod m × ZMod m))
    (hπ : ∀ a, π (binaryNegGrid n a) = binaryNegGrid m (φ a))
    (b : Binary.A m) :
    binaryEdgeArray n (coverTransfer φ (FreeAbelianGroup.of (b,(1 : Fin 2)))) =
      gridEdgePullback π (binaryEdgeArray m (FreeAbelianGroup.of (b,(1 : Fin 2)))) := by
  classical
  rw [coverTransfer, FreeAbelianGroup.lift_apply_of, map_sum, binaryEdgeArray_basis_y]
  have hh (a : Binary.A n) :
      binaryEdgeArray n (if φ a = b then FreeAbelianGroup.of (a,(1 : Fin 2)) else 0) =
        if φ a = b then (0,intPointDelta (binaryNegGrid n a)) else 0 := by
    by_cases h : φ a = b <;> simp [h, binaryEdgeArray_basis_y]
  simp_rw [hh]
  apply Prod.ext
  · funext x
    change (AddMonoidHom.fst (ZMod n × ZMod n → ℤ) (ZMod n × ZMod n → ℤ)) (∑ a : Binary.A n,
      if φ a = b then (0,intPointDelta (binaryNegGrid n a)) else 0) x = 0
    rw [map_sum]
    simp only [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro a _
    by_cases h : φ a = b <;> simp [h]

  · funext x
    change (AddMonoidHom.snd (ZMod n × ZMod n → ℤ) (ZMod n × ZMod n → ℤ)) (∑ a : Binary.A n,
      if φ a = b then (0,intPointDelta (binaryNegGrid n a)) else 0) x = _
    rw [map_sum]
    simp only [Finset.sum_apply]
    simp only [apply_ite, map_zero, gridEdgePullback]
    have hterm (a : Binary.A n) :
        (if φ a = b then (AddMonoidHom.snd (ZMod n × ZMod n → ℤ) (ZMod n × ZMod n → ℤ)) (0,intPointDelta (binaryNegGrid n a)) else 0) x =
          if φ a = b then intPointDelta (binaryNegGrid n a) x else 0 := by
      by_cases h : φ a = b <;> simp [h]
    try simp_rw [hterm]
    try simp only [ite_apply, Pi.zero_apply]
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

theorem coverTransfer_array (n m : ℕ) [NeZero n] [NeZero m]
    [Fintype (Binary.A n)] [DecidableEq (Binary.A m)] (φ : Binary.A n →* Binary.A m)
    (π : (ZMod n × ZMod n) → (ZMod m × ZMod m))
    (hπ : ∀ a, π (binaryNegGrid n a) = binaryNegGrid m (φ a))
    (e : Edges (Binary.A m) 2) :
    binaryEdgeArray n (coverTransfer φ e) =
      gridEdgePullback π (binaryEdgeArray m e) := by
  induction e using FreeAbelianGroup.induction_on with
  | zero => simp
  | of z =>
    obtain ⟨b,i⟩ := z
    fin_cases i
    · exact coverTransfer_array_basis_x n m φ π hπ b
    · exact coverTransfer_array_basis_y n m φ π hπ b
  | neg e he => simp [he]
  | add e f he hf => simp [he,hf]

#print axioms coverTransfer_array_basis_y
#print axioms coverTransfer_array


#print axioms coverTransfer_array_basis_x

end BurnsideRankTwo
