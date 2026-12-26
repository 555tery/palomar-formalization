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

theorem chartIndex_mul (i : Chart n) (g h : Binary.A n) :
    chartIndex i (g*h) = chartIndex i g + chartIndex i h := by
  rcases i with c|c <;> simp [chartIndex, Binary.xy_mul, mul_add] <;> ring

theorem chartIndex_one (i : Chart n) :
    chartIndex i (1 : Binary.A n) = 0 := by
  rcases i with c|c <;> simp [chartIndex]

noncomputable def chartIndexHom (i : Chart n) : Binary.A n →* Multiplicative (ZMod n) where
  toFun g := Multiplicative.ofAdd (chartIndex i g)
  map_one' := chartIndex_one i
  map_mul' := chartIndex_mul i

theorem chartIndex_kernel (i : Chart n) (g : Binary.A n) :
    chartIndex i g=0 ↔ Binary.xy g ∈ directionLine i := by
  rcases i with c|c
  · rw [chartIndex, directionLine, mem_slope]
    constructor <;> intro h <;> linear_combination h
  · rw [chartIndex, directionLine, mem_vertical]
    constructor <;> intro h <;> linear_combination h

theorem chartIndex_surjective (i : Chart n) : Function.Surjective (chartIndex i) := by
  intro r
  rcases i with c|c
  · refine ⟨Binary.Y n ^ r.val,?_⟩
    simp [chartIndex,xy_pow,nsmul_eq_mul]
  · refine ⟨Binary.X n ^ r.val,?_⟩
    simp [chartIndex,xy_pow,nsmul_eq_mul]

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
  change (∑ x : ZMod n, ((if x=a then 1 else 0 : ℤ) : RootIntegerRing ζ) *
    (integerRoot ζ)^x.val) = (integerRoot ζ)^a.val
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hx
    simp [hx]
  · simp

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
  | zero => simp <;> rfl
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
