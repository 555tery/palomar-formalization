module

public import BurnsideRankTwo.SignedChartQuotientSaturation
public import BurnsideRankTwo.ScalarTrace
public import BurnsideRankTwo.RankTwoProjection

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem chartLinear_eq_directionCoord {n : ℕ} [NeZero n] (i : Chart n) :
    chartLinear i = directionCoord i := by
  funext v
  rcases i with c|c
  · change -c*v.1+v.2 = v.2-c*v.1
    rw [neg_mul,sub_eq_add_neg,add_comm]
  · rfl

theorem cyclicFiberPush_eq_pushAlong {n : ℕ} [NeZero n] (i : Chart n) :
    cyclicFiberPush (chartLinear i) = pushAlong (directionCoord i) := by
  classical
  apply AddMonoidHom.ext
  intro f
  funext a
  simp only [cyclicFiberPush,pushAlong,AddMonoidHom.coe_mk,ZeroHom.coe_mk,chartLinear_eq_directionCoord]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : directionCoord i b=a <;> simp [h]

noncomputable def signedScalarQProjection (p k : ℕ) [Fact p.Prime] :
    ((ZMod (p^(k+1)) × ZMod (p^(k+1))) → ℤ) →+
      (Chart (p^(k+1)) → RootCyclicQ p k) where
  toFun f i := QuotientAddGroup.mk' _ (cyclicFiberPush (chartLinear i) f)
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp

theorem signedScalarQProjection_ker (p k : ℕ) [Fact p.Prime] :
    (signedScalarQProjection p k).ker=periodicFunctions (reducePlane p k) := by
  classical
  ext f
  constructor
  · intro hf
    rw [← rank_two_projectedAverages_ker p k]
    change projectedAverages (reducePlane p k) directionLine f=0
    funext i
    have hi := congrFun (show signedScalarQProjection p k f=0 from hf) i
    change QuotientAddGroup.mk' (periodicFunctions (reduceRing p k).toAddMonoidHom)
      (cyclicFiberPush (chartLinear i) f)=0 at hi
    have hper : cyclicFiberPush (chartLinear i) f ∈ periodicFunctions (reduceRing p k).toAddMonoidHom := by
      rw [← QuotientAddGroup.ker_mk' (periodicFunctions (reduceRing p k).toAddMonoidHom)]
      exact hi
    change QuotientAddGroup.mk' (periodicFunctions (reducePlane p k))
      (subgroupAverage (directionLine i) f)=0
    have hAvg : subgroupAverage (directionLine i) f ∈ periodicFunctions (reducePlane p k) := by
      intro a t ht
      rw [cyclicFiberPush_eq_pushAlong] at hper
      rw [← directionCoord_ker i,← pushAlong_average,← pushAlong_average,map_add]
      have hz : reduceRing p k (directionCoord i t)=0 := by
        rw [directionCoord_commutes,show reducePlane p k t=0 from ht,map_zero]
      exact hper (directionCoord i a) (directionCoord i t) hz
    rw [← QuotientAddGroup.ker_mk' (periodicFunctions (reducePlane p k))] at hAvg
    exact hAvg
  · intro hf
    change signedScalarQProjection p k f=0
    funext i
    change QuotientAddGroup.mk' (periodicFunctions (reduceRing p k).toAddMonoidHom)
      (cyclicFiberPush (chartLinear i) f)=0
    have hi : cyclicFiberPush (chartLinear i) f ∈ periodicFunctions (reduceRing p k).toAddMonoidHom := by
      rw [cyclicFiberPush_eq_pushAlong]
      intro y t ht
      obtain ⟨a,rfl⟩ := directionCoord_surjective i y
      obtain ⟨u,hu,rfl⟩ := directionCoord_lift_kernel p k i t ht
      rw [← map_add,pushAlong_average,pushAlong_average]
      exact average_invariant_other (directionCoord i).ker (reducePlane p k).ker f hf a u hu
    rw [← QuotientAddGroup.ker_mk' (periodicFunctions (reduceRing p k).toAddMonoidHom)] at hi
    exact hi

#print axioms signedScalarQProjection_ker

end BurnsideRankTwo
