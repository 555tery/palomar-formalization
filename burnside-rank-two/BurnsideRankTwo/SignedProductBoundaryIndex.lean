module

public import BurnsideRankTwo.SignedScalarSaturation
public import BurnsideRankTwo.MixedProductBoundary
public import BurnsideRankTwo.GraphSaturationArrayBridge
public import BurnsideRankTwo.ProjectedTorusComparison

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

abbrev SignedOmega (p k : ℕ) := Chart (p^(k+1)) → RootCyclicQ p k

def signedChartStep {n : ℕ} (i : Chart n) : ℕ :=
  match i with
  | Sum.inl c => (-c).val
  | Sum.inr c => (-c.val).val

def signedChartSwap {n : ℕ} (i : Chart n) : Bool :=
  match i with
  | Sum.inl _ => false
  | Sum.inr _ => true

noncomputable def signedProductBoundary (p k : ℕ) :
    (SignedOmega p k × SignedOmega p k) →+ SignedOmega p k :=
  mixedProductBoundary (p^(k+1)) (reduceRing p k).toAddMonoidHom signedChartStep signedChartSwap

theorem signedProductBoundary_apply (p k : ℕ) (x : SignedOmega p k × SignedOmega p k)
    (i : Chart (p^(k+1))) :
    signedProductBoundary p k x i = signedChartQBoundary p k i (x.1 i,x.2 i) := by
  rcases i with c|c <;> rfl

theorem signedProductBoundary_index (p k : ℕ) [Fact p.Prime] :
    (signedProductBoundary p k).range.index = p^((p+1)*p^k) := by
  classical
  unfold signedProductBoundary
  rw [mixedProductBoundary_index _ _ p _ (reduceRing_surjective p k)
    (reduction_fiber_card p k Fact.out),
    ← Nat.card_eq_fintype_card,normalized_direction_count p k (Fact.out : p.Prime)]

theorem signedProductBoundary_scaled_index (p k : ℕ) [Fact p.Prime] :
    (scaledSubgroup (p^(k+1)) (signedProductBoundary p k).ker).relIndex
        (signedProductBoundary p k).ker =
      (timesHom (A:=SignedOmega p k) (p^(k+1))).range.index := by
  exact mixedProductBoundary_scaled_index _ _ signedChartStep signedChartSwap _

noncomputable def signedPairGraphProjection (p k : ℕ) [Fact p.Prime] :
    Edges (Binary.A (p^(k+1))) 2 →+ (SignedOmega p k × SignedOmega p k) :=
  (pairedProjection (signedScalarQProjection p k)).comp
    (binaryEdgeArray (p^(k+1))).toAddMonoidHom

theorem signedPairGraphProjection_apply (p k : ℕ) [Fact p.Prime]
    (e : Edges (Binary.A (p^(k+1))) 2) (i : Chart (p^(k+1))) :
    ((signedPairGraphProjection p k e).1 i,(signedPairGraphProjection p k e).2 i) =
      signedChartQProjection p k e i := by
  rw [signedChartQProjection_binaryEdgeArray]
  rfl

theorem signedPairGraphProjection_ker (p k : ℕ) [Fact p.Prime] :
    (signedPairGraphProjection p k).ker=(signedChartQProjection p k).ker := by
  ext e
  constructor
  · intro he
    change signedChartQProjection p k e=0
    funext i
    rw [← signedPairGraphProjection_apply]
    have h : signedPairGraphProjection p k e=0 := he
    rw [h]
    rfl
  · intro he
    change signedPairGraphProjection p k e=0
    apply Prod.ext <;> funext i
    · have h := congrFun (show signedChartQProjection p k e=0 from he) i
      rw [← signedPairGraphProjection_apply] at h
      exact congrArg Prod.fst h
    · have h := congrFun (show signedChartQProjection p k e=0 from he) i
      rw [← signedPairGraphProjection_apply] at h
      exact congrArg Prod.snd h

theorem signedPairGraphProjection_relation_eq_scaling (p k : ℕ) [Fact p.Prime] :
    (analyticRelationLattice (p^(k+1))).map (signedPairGraphProjection p k) =
      scaledSubgroup (p^(k+1)) (signedProductBoundary p k).ker := by
  classical
  have hζ := Complex.isPrimitiveRoot_exp (p^(k+1)) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  ext F
  constructor
  · rintro ⟨e,he,rfl⟩
    have hh := (signedChartQ_saturation p k Fact.out hζ _).mp ⟨e,he,rfl⟩
    choose v hv hproj using hh
    refine ⟨(fun i => (v i).1,fun i => (v i).2),?_,?_⟩
    · change signedProductBoundary p k _=0
      funext i
      rw [signedProductBoundary_apply]
      exact hv i
    · apply Prod.ext <;> funext i
      · exact congrArg Prod.fst ((hproj i).trans (signedPairGraphProjection_apply p k e i).symm)
      · exact congrArg Prod.snd ((hproj i).trans (signedPairGraphProjection_apply p k e i).symm)
  · rintro ⟨V,hV,rfl⟩
    have hh (i : Chart (p^(k+1))) : signedChartQBoundary p k i (V.1 i,V.2 i)=0 := by
      rw [← signedProductBoundary_apply]
      exact congrFun (show signedProductBoundary p k V=0 from hV) i
    obtain ⟨e,he,hproj⟩ := (signedChartQ_saturation p k Fact.out hζ
      (fun i => p^(k+1) • (V.1 i,V.2 i))).mpr (fun i => ⟨_,hh i,rfl⟩)
    refine ⟨e,he,?_⟩
    apply Prod.ext <;> funext i
    · exact congrArg Prod.fst ((signedPairGraphProjection_apply p k e i).trans (congrFun hproj i))
    · exact congrArg Prod.snd ((signedPairGraphProjection_apply p k e i).trans (congrFun hproj i))

theorem signedScalarQProjection_directionSum_eq_scaling (p k : ℕ) [Fact p.Prime] :
    (directionSum (directionLine (R := ZMod (p^(k+1))))).map (signedScalarQProjection p k) =
      (timesHom (A:=SignedOmega p k) (p^(k+1))).range := by
  ext F
  exact signedScalarQ_saturation p k F

theorem signedPrimitive_scaling_index_comparison (p k : ℕ) [Fact p.Prime] :
    ((analyticRelationLattice (p^(k+1))).map (signedPairGraphProjection p k)).relIndex
        (signedProductBoundary p k).ker =
      ((directionSum (directionLine (R := ZMod (p^(k+1))))).map
        (signedScalarQProjection p k)).index := by
  rw [signedPairGraphProjection_relation_eq_scaling,signedScalarQProjection_directionSum_eq_scaling]
  exact signedProductBoundary_scaled_index p k

#print axioms signedProductBoundary_index
#print axioms signedPrimitive_scaling_index_comparison

end BurnsideRankTwo
