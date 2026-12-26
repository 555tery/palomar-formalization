module

public import BurnsideRankTwo.CyclotomicStepBridge
public import BurnsideRankTwo.ChartPushforward

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088
open scoped BigOperators

variable {K : Type} [Field K] [CharZero K]

noncomputable def rootQuotientPairEval (p k : ℕ) (hp : p.Prime) {ζ : K}
    [NeZero (p^(k+1))] (hζ : IsPrimitiveRoot ζ (p^(k+1))) :
    (RootCyclicQ p k × RootCyclicQ p k) →+ (RootIntegerRing ζ × RootIntegerRing ζ) where
  toFun v := (cyclicQuotientEvalReverse p k hp hζ v.1,cyclicQuotientEvalReverse p k hp hζ v.2)
  map_zero' := by simp <;> rfl
  map_add' x y := by simp

theorem rootQuotientPairEval_injective (p k : ℕ) (hp : p.Prime) {ζ : K}
    [NeZero (p^(k+1))] (hζ : IsPrimitiveRoot ζ (p^(k+1))) :
    Function.Injective (rootQuotientPairEval p k hp hζ) := by
  intro u v he
  apply Prod.ext
  · exact cyclicQuotientEvalReverse_injective p k hp hζ (congrArg Prod.fst he)
  · exact cyclicQuotientEvalReverse_injective p k hp hζ (congrArg Prod.snd he)

theorem rootQuotientPairEval_surjective (p k : ℕ) (hp : p.Prime) {ζ : K}
    [NeZero (p^(k+1))] (hζ : IsPrimitiveRoot ζ (p^(k+1))) :
    Function.Surjective (rootQuotientPairEval p k hp hζ) := by
  intro u
  obtain ⟨a,ha⟩ := cyclicQuotientEvalReverse_surjective p k hp hζ u.1
  obtain ⟨b,hb⟩ := cyclicQuotientEvalReverse_surjective p k hp hζ u.2
  exact ⟨(a,b),Prod.ext ha hb⟩

theorem rootQuotientPairEval_nsmul (p k : ℕ) (hp : p.Prime) {ζ : K}
    [NeZero (p^(k+1))] (hζ : IsPrimitiveRoot ζ (p^(k+1))) (r : ℕ) (v : RootCyclicQ p k × RootCyclicQ p k) :
    rootQuotientPairEval p k hp hζ (r • v) =
      pairScale (r : RootIntegerRing ζ) (rootQuotientPairEval p k hp hζ v) := by
  rw [map_nsmul]
  apply Prod.ext <;> simp [pairScale,nsmul_eq_mul]

noncomputable def signedChartQBoundary (p k : ℕ) (i : Chart (p^(k+1)))
    (v : RootCyclicQ p k × RootCyclicQ p k) : RootCyclicQ p k :=
  match i with
  | Sum.inl c => cyclicQuotientBoundary (p^(k+1)) (-c).val (reduceRing p k).toAddMonoidHom v
  | Sum.inr c => cyclicQuotientBoundary (p^(k+1)) (-c.val).val (reduceRing p k).toAddMonoidHom (v.2,v.1)

theorem signedChartQBoundary_zero_iff_characterCycle (p k : ℕ) (hp : p.Prime) {ζ : K}
    [NeZero (p^(k+1))] (hζ : IsPrimitiveRoot ζ (p^(k+1)))
    (i : Chart (p^(k+1))) (v : RootCyclicQ p k × RootCyclicQ p k) :
    signedChartQBoundary p k i v=0 ↔
      rootQuotientPairEval p k hp hζ v ∈ charCycleKernel (Binary.P (p^(k+1)))
        (chartChar (integerRoot_primitive hζ).pow_eq_one i) := by
  let E := cyclicQuotientEvalReverse p k hp hζ
  have he : signedChartQBoundary p k i v=0 ↔ E (signedChartQBoundary p k i v)=0 := by
    constructor
    · intro h
      rw [h,map_zero]
    · intro h
      apply cyclicQuotientEvalReverse_injective p k hp hζ
      simpa using h
  rw [he]
  rcases i with c|c
  · change E (cyclicQuotientStepDifference (p^(k+1)) (-c).val (reduceRing p k).toAddMonoidHom v.1 +
       cyclicQuotientDifference (p^(k+1)) (reduceRing p k).toAddMonoidHom v.2)=0 ↔ _
    rw [map_add,cyclicQuotientEvalReverse_step p k _ hp hζ,cyclicQuotientEvalReverse_difference p k hp hζ]
    change _ ↔ (chartChar (integerRoot_primitive hζ).pow_eq_one (Sum.inl c)
        (Binary.X (p^(k+1)))-1)*E v.1 +
      (chartChar (integerRoot_primitive hζ).pow_eq_one (Sum.inl c)
        (Binary.Y (p^(k+1)))-1)*E v.2=0
    rw [ZMod.natCast_zmod_val,chartChar_slope_Y (integerRoot_primitive hζ).pow_eq_one c]
    rw [show chartChar (integerRoot_primitive hζ).pow_eq_one (Sum.inl c) (Binary.X (p^(k+1))) =
      (integerRoot ζ)^(-c).val from torusChar_X (integerRoot_primitive hζ).pow_eq_one (-c) 1]
  · change E (cyclicQuotientStepDifference (p^(k+1)) (-c.val).val (reduceRing p k).toAddMonoidHom v.2 +
       cyclicQuotientDifference (p^(k+1)) (reduceRing p k).toAddMonoidHom v.1)=0 ↔ _
    rw [map_add,cyclicQuotientEvalReverse_step p k _ hp hζ,cyclicQuotientEvalReverse_difference p k hp hζ]
    change _ ↔ (chartChar (integerRoot_primitive hζ).pow_eq_one (Sum.inr c)
        (Binary.X (p^(k+1)))-1)*E v.1 +
      (chartChar (integerRoot_primitive hζ).pow_eq_one (Sum.inr c)
        (Binary.Y (p^(k+1)))-1)*E v.2=0
    rw [ZMod.natCast_zmod_val,chartChar_vertical_X (integerRoot_primitive hζ).pow_eq_one c]
    rw [show chartChar (integerRoot_primitive hζ).pow_eq_one (Sum.inr c) (Binary.Y (p^(k+1))) =
      (integerRoot ζ)^(-c.val).val from torusChar_Y (integerRoot_primitive hζ).pow_eq_one 1 (-c.val)]
    rw [add_comm]

theorem cyclicReverse_delta_neg {n : ℕ} (a : ZMod n) :
    cyclicReverseArray n (cyclicDelta (-a)) = cyclicDelta a := by
  classical
  funext x
  change (if -x=-a then 1 else 0 : ℤ) = if x=a then 1 else 0
  simp

theorem edgePushforward_reverse_neg {D : Type} [Group D] {n : ℕ}
    (q : D → ZMod n) (e : Edges D 2) :
    (cyclicReverseArray n (edgePushforward (fun g => -q g) e).1,
      cyclicReverseArray n (edgePushforward (fun g => -q g) e).2) =
      edgePushforward q e := by
  induction e using FreeAbelianGroup.induction_on with
  | zero => simp <;> rfl
  | of a =>
    obtain ⟨g,i⟩ := a
    fin_cases i <;>
      simp [edgePushforward,FreeAbelianGroup.lift_apply_of,cyclicReverse_delta_neg]
  | neg a ha =>
    have hx := congrArg Prod.fst ha
    have hy := congrArg Prod.snd ha
    simp only [Prod.fst_mk,Prod.snd_mk] at hx hy
    apply Prod.ext <;> simp [hx,hy]
  | add a b ha hb =>
    have hax := congrArg Prod.fst ha
    have hay := congrArg Prod.snd ha
    have hbx := congrArg Prod.fst hb
    have hby := congrArg Prod.snd hb
    simp only [Prod.fst_mk,Prod.snd_mk] at hax hay hbx hby
    apply Prod.ext <;> simp [hax,hay,hbx,hby]

noncomputable def signedChartQProjection (p k : ℕ) :
    Edges (Binary.A (p^(k+1))) 2 →+ (Chart (p^(k+1)) → RootCyclicQ p k × RootCyclicQ p k) where
  toFun e i := (QuotientAddGroup.mk' _ (edgePushforward (fun g => -chartIndex i g) e).1,
      QuotientAddGroup.mk' _ (edgePushforward (fun g => -chartIndex i g) e).2)
  map_zero' := by funext i; simp <;> rfl
  map_add' x y := by funext i; simp

theorem signedChartQProjection_eval (p k : ℕ) (hp : p.Prime) {ζ : K}
    [NeZero (p^(k+1))] (hζ : IsPrimitiveRoot ζ (p^(k+1)))
    (e : Edges (Binary.A (p^(k+1))) 2) (i : Chart (p^(k+1))) :
    rootQuotientPairEval p k hp hζ (signedChartQProjection p k e i) =
      chartProjection (integerRoot_primitive hζ) e i := by
  change (cyclicQuotientEvalReverse p k hp hζ (QuotientAddGroup.mk' _ (edgePushforward (fun g => -chartIndex i g) e).1),
    cyclicQuotientEvalReverse p k hp hζ (QuotientAddGroup.mk' _ (edgePushforward (fun g => -chartIndex i g) e).2)) = _
  rw [cyclicQuotientEvalReverse_mk p k hp hζ,cyclicQuotientEvalReverse_mk p k hp hζ,
    chartProjection_via_pushforward hζ e i]
  have he := edgePushforward_reverse_neg (chartIndex i) e
  apply Prod.ext
  · exact congrArg (cyclicEvaluation (p^(k+1)) ζ) (congrArg Prod.fst he)
  · exact congrArg (cyclicEvaluation (p^(k+1)) ζ) (congrArg Prod.snd he)

theorem signedChartQ_saturation (p k : ℕ) (hp : p.Prime) {ζ : K}
    [NeZero (p^(k+1))] (hζ : IsPrimitiveRoot ζ (p^(k+1)))
    [Fintype (Chart (p^(k+1)))]
    (F : Chart (p^(k+1)) → RootCyclicQ p k × RootCyclicQ p k) :
    F ∈ (analyticRelationLattice (p^(k+1))).map (signedChartQProjection p k) ↔
      ∀ i, ∃ v : RootCyclicQ p k × RootCyclicQ p k,
        signedChartQBoundary p k i v=0 ∧ p^(k+1) • v = F i := by
  let E := rootQuotientPairEval p k hp hζ
  have hn : 1<p^(k+1) := by
    rw [pow_succ]
    exact hp.one_lt.trans_le (by
      have he := Nat.mul_le_mul_right p (Nat.succ_le_of_lt (pow_pos hp.pos k))
      simpa using he)
  constructor
  · rintro ⟨e,he,rfl⟩ i
    have hg := (cyclotomic_integer_graph_saturation hζ hn (chartProjection (integerRoot_primitive hζ) e)).1 ⟨e,he,rfl⟩ i
    obtain ⟨w,hw,hh⟩ := hg
    obtain ⟨v,hv⟩ := rootQuotientPairEval_surjective p k hp hζ w
    refine ⟨v,?_ ,?_⟩
    · apply (signedChartQBoundary_zero_iff_characterCycle p k hp hζ i v).2
      rw [hv]
      exact hw
    · apply rootQuotientPairEval_injective p k hp hζ
      rw [rootQuotientPairEval_nsmul p k hp hζ,hv,signedChartQProjection_eval p k hp hζ]
      exact hh
  · intro hF
    let G := fun i => E (F i)
    have hG : ∀ i, G i ∈ scaledCharKernel (Binary.P (p^(k+1)))
        (chartChar (integerRoot_primitive hζ).pow_eq_one i) (p^(k+1)) := by
      intro i
      obtain ⟨v,hv,hh⟩ := hF i
      refine ⟨E v, (signedChartQBoundary_zero_iff_characterCycle p k hp hζ i v).1 hv,?_⟩
      change pairScale ((p^(k+1) : ℕ) : RootIntegerRing ζ) (E v) = E (F i)
      rw [← rootQuotientPairEval_nsmul p k hp hζ, hh]
    obtain ⟨e,he,hproj⟩ := (cyclotomic_integer_graph_saturation hζ hn G).2 hG
    refine ⟨e,he,?_⟩
    funext i
    apply rootQuotientPairEval_injective p k hp hζ
    rw [signedChartQProjection_eval]
    exact congrFun hproj i

theorem signedChartQProjection_via_fibers (p k : ℕ) [NeZero (p^(k+1))]
    (arr : Edges (Binary.A (p^(k+1))) 2 →+
      ((Binary.T (p^(k+1)) → ℤ) × (Binary.T (p^(k+1)) → ℤ)))
    (harr : ∀ a : Binary.A (p^(k+1)) × Fin 2, arr (FreeAbelianGroup.of a) =
      if a.2=0 then (finiteDelta (-Binary.xy a.1),0)
      else (0,finiteDelta (-Binary.xy a.1)))
    (e : Edges (Binary.A (p^(k+1))) 2) (i : Chart (p^(k+1))) :
    signedChartQProjection p k e i =
      (QuotientAddGroup.mk' _ (cyclicFiberPush (chartLinear i) (arr e).1),
       QuotientAddGroup.mk' _ (cyclicFiberPush (chartLinear i) (arr e).2)) := by
  have hq : (fun g => -chartIndex i g) = chartLinear i ∘ fun g => -Binary.xy g := by
    funext g
    simp [chartIndex_via_negative_coords]
  have he := edgePushforward_via_fibers (fun g : Binary.A (p^(k+1)) => -Binary.xy g)
    (chartLinear i) arr harr e
  change (QuotientAddGroup.mk' _ (edgePushforward (fun g => -chartIndex i g) e).1,
    QuotientAddGroup.mk' _ (edgePushforward (fun g => -chartIndex i g) e).2) = _
  rw [hq,he]

#print axioms signedChartQProjection_via_fibers

#print axioms signedChartQ_saturation

end BurnsideRankTwo
