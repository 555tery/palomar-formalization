module

public import BurnsideRankTwo.CyclotomicQuotient
public import BurnsideRankTwo.ChartCharacters

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088
open scoped BigOperators

variable {K D : Type} [Field K] [CharZero K] [Group D] {n : ℕ} [NeZero n]

noncomputable def chartIndex (i : Chart n) (g : Binary.A n) : ZMod n :=
  match i with
  | Sum.inl c => -c*(Binary.xy g).1+(Binary.xy g).2
  | Sum.inr c => (Binary.xy g).1-c.val*(Binary.xy g).2

theorem chartChar_eq_pow_chartIndex {ζ : K} (hζ : IsPrimitiveRoot ζ n) (i : Chart n)
    (g : Binary.A n) :
    chartChar (integerRoot_primitive hζ).pow_eq_one i g =
      (integerRoot ζ)^(chartIndex i g).val := by
  rcases i with c|c
  · simp [chartIndex,chartChar,torusChar]
  · simp [chartIndex,chartChar,torusChar,sub_eq_add_neg]

noncomputable def cyclicDelta (a : ZMod n) : ZMod n → ℤ :=
  fun x => if x=a then 1 else 0

theorem cyclicEvaluation_delta (ζ : K) (a : ZMod n) :
    cyclicEvaluation n ζ (cyclicDelta a) = (integerRoot ζ)^a.val := by
  classical
  simp [cyclicEvaluation,cyclicDelta]

noncomputable def vertexPushforward (q : D → ZMod n) :
    FreeAbelianGroup D →+ (ZMod n → ℤ) :=
  FreeAbelianGroup.lift fun g => cyclicDelta (q g)

noncomputable def edgePushforward (q : D → ZMod n) :
    Edges D 2 →+ ((ZMod n → ℤ)×(ZMod n → ℤ)) :=
  FreeAbelianGroup.lift fun z => if z.2=0 then (cyclicDelta (q z.1),0)
    else (0,cyclicDelta (q z.1))

theorem vertex_eval_via_pushforward (ζ : K) (χ : D →* RootIntegerRing ζ)
    (q : D → ZMod n)
    (hχ : ∀ a, χ a = (integerRoot ζ)^(q a).val)
    (e : FreeAbelianGroup D) :
    charVertexEval χ e = cyclicEvaluation n ζ (vertexPushforward q e) := by
  induction e using FreeAbelianGroup.induction_on with
  | zero => simp
  | of a =>
    simp [charVertexEval,vertexPushforward,FreeAbelianGroup.lift_apply_of,
      cyclicEvaluation_delta,hχ]
  | neg a ha => simp [ha]
  | add a b ha hb => simp [ha,hb]

theorem edge_eval_via_pushforward (ζ : K) (χ : D →* RootIntegerRing ζ)
    (q : D → ZMod n)
    (hχ : ∀ a, χ a = (integerRoot ζ)^(q a).val)
    (e : Edges D 2) :
    charEdgeEval χ e = (cyclicEvaluation n ζ (edgePushforward q e).1,
      cyclicEvaluation n ζ (edgePushforward q e).2) := by
  induction e using FreeAbelianGroup.induction_on with
  | zero => simp; rfl
  | of a =>
    obtain ⟨g,i⟩ := a
    fin_cases i <;>
      simp [charEdgeEval,edgePushforward,FreeAbelianGroup.lift_apply_of,cyclicEvaluation_delta,hχ]
  | neg a ha => simp [ha]
  | add a b ha hb => simp [ha,hb]

theorem chartProjection_via_pushforward {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (e : Edges (Binary.A n) 2) (i : Chart n) :
    chartProjection (integerRoot_primitive hζ) e i =
      (cyclicEvaluation n ζ (edgePushforward (chartIndex i) e).1,
       cyclicEvaluation n ζ (edgePushforward (chartIndex i) e).2) :=
  edge_eval_via_pushforward ζ _ _ (chartChar_eq_pow_chartIndex hζ i) e

#print axioms chartProjection_via_pushforward

end BurnsideRankTwo
