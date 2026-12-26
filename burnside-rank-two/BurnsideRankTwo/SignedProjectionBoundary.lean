module

public import BurnsideRankTwo.GraphSaturationArrayBridge

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088

variable {K : Type} [Field K] [CharZero K]

theorem signedChartQBoundary_eval (p k : ℕ) (hp : p.Prime) {ζ : K}
    [NeZero (p^(k+1))] (hζ : IsPrimitiveRoot ζ (p^(k+1)))
    (i : Chart (p^(k+1))) (v : RootCyclicQ p k × RootCyclicQ p k) :
    cyclicQuotientEvalReverse p k hp hζ (signedChartQBoundary p k i v) =
      (chartChar (integerRoot_primitive hζ).pow_eq_one i (Binary.X (p^(k+1)))-1) *
        (rootQuotientPairEval p k hp hζ v).1 +
      (chartChar (integerRoot_primitive hζ).pow_eq_one i (Binary.Y (p^(k+1)))-1) *
        (rootQuotientPairEval p k hp hζ v).2 := by
  let E := cyclicQuotientEvalReverse p k hp hζ
  rcases i with c|c
  · change E (cyclicQuotientStepDifference (p^(k+1)) (-c).val (reduceRing p k).toAddMonoidHom v.1 +
       cyclicQuotientDifference (p^(k+1)) (reduceRing p k).toAddMonoidHom v.2) = _
    rw [map_add,cyclicQuotientEvalReverse_step p k _ hp hζ,cyclicQuotientEvalReverse_difference p k hp hζ]
    change _ = (chartChar (integerRoot_primitive hζ).pow_eq_one (Sum.inl c) (Binary.X (p^(k+1)))-1)*E v.1 +
      (chartChar (integerRoot_primitive hζ).pow_eq_one (Sum.inl c) (Binary.Y (p^(k+1)))-1)*E v.2
    rw [ZMod.natCast_zmod_val,chartChar_slope_Y (integerRoot_primitive hζ).pow_eq_one c]
    rw [show chartChar (integerRoot_primitive hζ).pow_eq_one (Sum.inl c) (Binary.X (p^(k+1))) =
      (integerRoot ζ)^(-c).val from torusChar_X (integerRoot_primitive hζ).pow_eq_one (-c) 1]
  · change E (cyclicQuotientStepDifference (p^(k+1)) (-c.val).val (reduceRing p k).toAddMonoidHom v.2 +
       cyclicQuotientDifference (p^(k+1)) (reduceRing p k).toAddMonoidHom v.1) = _
    rw [map_add,cyclicQuotientEvalReverse_step p k _ hp hζ,cyclicQuotientEvalReverse_difference p k hp hζ]
    change _ = (chartChar (integerRoot_primitive hζ).pow_eq_one (Sum.inr c) (Binary.X (p^(k+1)))-1)*E v.1 +
      (chartChar (integerRoot_primitive hζ).pow_eq_one (Sum.inr c) (Binary.Y (p^(k+1)))-1)*E v.2
    rw [ZMod.natCast_zmod_val,chartChar_vertical_X (integerRoot_primitive hζ).pow_eq_one c]
    rw [show chartChar (integerRoot_primitive hζ).pow_eq_one (Sum.inr c) (Binary.Y (p^(k+1))) =
      (integerRoot ζ)^(-c.val).val from torusChar_Y (integerRoot_primitive hζ).pow_eq_one 1 (-c.val)]
    rw [add_comm]

noncomputable def signedVertexQProjection (p k : ℕ) :
    FreeAbelianGroup (Binary.A (p^(k+1))) →+ (Chart (p^(k+1)) → RootCyclicQ p k) where
  toFun e i := QuotientAddGroup.mk' _ (vertexPushforward (fun g => -chartIndex i g) e)
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp

theorem vertexPushforward_reverse_neg {D : Type} [Group D] {n : ℕ}
    (q : D → ZMod n) (e : FreeAbelianGroup D) :
    cyclicReverseArray n (vertexPushforward (fun g => -q g) e) = vertexPushforward q e := by
  induction e using FreeAbelianGroup.induction_on with
  | zero => simp
  | of a =>
    simp [vertexPushforward,FreeAbelianGroup.lift_apply_of,cyclicReverse_delta_neg]
  | neg a ha => simp [ha]
  | add a b ha hb => simp [ha,hb]

theorem signedVertexQProjection_eval (p k : ℕ) (hp : p.Prime) {ζ : K}
    [NeZero (p^(k+1))] (hζ : IsPrimitiveRoot ζ (p^(k+1)))
    (e : FreeAbelianGroup (Binary.A (p^(k+1)))) (i : Chart (p^(k+1))) :
    cyclicQuotientEvalReverse p k hp hζ (signedVertexQProjection p k e i) =
      charVertexEval (chartChar (integerRoot_primitive hζ).pow_eq_one i) e := by
  change cyclicQuotientEvalReverse p k hp hζ (QuotientAddGroup.mk' _ (vertexPushforward (fun g => -chartIndex i g) e)) = _
  rw [cyclicQuotientEvalReverse_mk p k hp hζ,vertexPushforward_reverse_neg]
  exact (vertex_eval_via_pushforward ζ _ _ (chartChar_eq_pow_chartIndex hζ i) e).symm

theorem signed_projection_boundary_commutes (p k : ℕ) (hp : p.Prime) {ζ : K}
    [NeZero (p^(k+1))] (hζ : IsPrimitiveRoot ζ (p^(k+1)))
    (e : Edges (Binary.A (p^(k+1))) 2) (i : Chart (p^(k+1))) :
    signedChartQBoundary p k i (signedChartQProjection p k e i) =
      signedVertexQProjection p k (edgeBoundary (Binary.P (p^(k+1))) e) i := by
  apply cyclicQuotientEvalReverse_injective p k hp hζ
  rw [signedChartQBoundary_eval p k hp hζ,signedChartQProjection_eval p k hp hζ,
    signedVertexQProjection_eval p k hp hζ]
  exact (char_boundary_eval (Binary.P (p^(k+1))) (chartChar (integerRoot_primitive hζ).pow_eq_one i) e).symm

theorem vertexPushforward_via_fibers {D B : Type} [Group D] [Fintype B] {n : ℕ} [NeZero n]
    (coord : D → B) (q : B → ZMod n) (arr : FreeAbelianGroup D →+ (B→ℤ))
    (harr : ∀ a : D, arr (FreeAbelianGroup.of a) = finiteDelta (coord a))
    (e : FreeAbelianGroup D) :
    vertexPushforward (q ∘ coord) e = cyclicFiberPush q (arr e) := by
  induction e using FreeAbelianGroup.induction_on with
  | zero => simp
  | of a =>
    rw [harr,cyclicFiberPush_delta]
    simp [vertexPushforward,FreeAbelianGroup.lift_apply_of]
  | neg a ha => simp [ha]
  | add a b ha hb => simp [ha,hb]

theorem signedVertexQProjection_binaryVertexArray (p k : ℕ) [NeZero (p^(k+1))]
    (e : FreeAbelianGroup (Binary.A (p^(k+1)))) (i : Chart (p^(k+1))) :
    signedVertexQProjection p k e i =
      QuotientAddGroup.mk' _ (cyclicFiberPush (chartLinear i) (binaryVertexArray (p^(k+1)) e)) := by
  have hq : (fun g => -chartIndex i g) = chartLinear i ∘ fun g => -Binary.xy g := by
    funext g
    simp [chartIndex_via_negative_coords]
  have he := vertexPushforward_via_fibers (fun g : Binary.A (p^(k+1)) => -Binary.xy g)
    (chartLinear i) (binaryVertexArray (p^(k+1))).toAddMonoidHom (by
      intro a
      change binaryVertexArray (p^(k+1)) (FreeAbelianGroup.of a) = finiteDelta (-Binary.xy a)
      rw [binaryVertexArray_basis,intPointDelta_eq_finiteDelta]
      rfl) e
  change QuotientAddGroup.mk' _ (vertexPushforward (fun g => -chartIndex i g) e) = _
  rw [hq,he]
  rfl

#print axioms signed_projection_boundary_commutes
#print axioms signedVertexQProjection_binaryVertexArray

end BurnsideRankTwo
