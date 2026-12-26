module

public import BurnsideRankTwo.SignedChartQuotientSaturation
public import BurnsideRankTwo.ScalarTrace

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

def chartLinearHom {n : ℕ} [NeZero n] (i : Chart n) :
    (ZMod n × ZMod n) →+ ZMod n where
  toFun := chartLinear i
  map_zero' := by rcases i with c|c <;> simp [chartLinear]
  map_add' x y := by
    rcases i with c|c
    · change -c*(x.1+y.1)+(x.2+y.2) = (-c*x.1+x.2)+(-c*y.1+y.2); ring
    · change (x.1+y.1)-c.val*(x.2+y.2) = (x.1-c.val*x.2)+(y.1-c.val*y.2); ring

theorem chartLinearHom_ker {n : ℕ} [NeZero n] (i : Chart n) :
    (chartLinearHom i).ker = directionLine i := by
  ext v
  rcases i with c|c
  · change -c*v.1+v.2=0 ↔ -c*v.1+1*v.2=0
    simp
  · change v.1-c.val*v.2=0 ↔ 1*v.1+(-c.val)*v.2=0
    rw [one_mul,neg_mul,sub_eq_add_neg]

theorem cyclicFiberPush_equals_average {A : Type} [AddCommGroup A] [Fintype A]
    {n : ℕ} [NeZero n] (q : A →+ ZMod n) (f : A → ℤ) (a : A) :
    cyclicFiberPush q f (q a) = subgroupAverage q.ker f a := by
  classical
  letI : Fintype q.ker := Fintype.ofFinite q.ker
  letI : Fintype {b : A // q b=q a} := Fintype.ofFinite _
  change (∑ b : A, if q b=q a then f b else 0) = ∑ t : q.ker, f (a+t.val)
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype _ (by simp : ∀ b : A, b ∈ Finset.univ.filter (fun x => q x=q a) ↔ q b=q a)]
  let e : q.ker ≃ {b : A // q b=q a} where
    toFun t := ⟨a+t.val, by rw [map_add,show q t.val=0 from t.property,add_zero]⟩
    invFun b := ⟨b.val-a,by change q (b.val-a)=0; rw [map_sub,b.property,sub_self]⟩
    left_inv t := by apply Subtype.ext; simp
    right_inv b := by apply Subtype.ext; abel
  exact Fintype.sum_equiv e.symm _ _ (by intro b; change f b.val=f (a+(b.val-a)); congr 1; abel)

theorem chartLinear_reduce_zero (p k : ℕ) [Fact p.Prime]
    (i : Chart (p^(k+1))) (v : ZMod (p^(k+1)) × ZMod (p^(k+1)))
    (hv : reducePlane p k v=0) :
    reduceRing p k (chartLinear i v)=0 := by
  have hx : reduceRing p k v.1=0 := congrArg Prod.fst hv
  have hy : reduceRing p k v.2=0 := congrArg Prod.snd hv
  rcases i with c|c <;> simp [chartLinear,map_add,map_sub,map_mul,hx,hy]

theorem cyclicFiberPush_periodic_of_grid (p k : ℕ) [Fact p.Prime]
    (i : Chart (p^(k+1))) (f : (ZMod (p^(k+1)) × ZMod (p^(k+1))) → ℤ)
    (hf : f ∈ periodicFunctions (reducePlane p k)) :
    cyclicFiberPush (chartLinear i) f ∈ periodicFunctions (reduceRing p k).toAddMonoidHom := by
  classical
  intro y t ht
  let q := chartLinearHom i
  have hs : ∃ v, q v=t ∧ reducePlane p k v=0 := by
    rcases i with c|c
    · refine ⟨(0,t),?_,?_⟩
      · change -c*0+t=t; simp
      · change (reduceRing p k 0,reduceRing p k t)=(0,0)
        rw [map_zero,show reduceRing p k t=0 from ht]
    · refine ⟨(t,0),?_,?_⟩
      · change t-c.val*0=t; simp
      · change (reduceRing p k t,reduceRing p k 0)=(0,0)
        rw [map_zero,show reduceRing p k t=0 from ht]
  obtain ⟨v,hqv,hv⟩ := hs
  change (∑ b, if q b=y+t then f b else 0) = ∑ b, if q b=y then f b else 0
  refine Fintype.sum_equiv (Equiv.addRight v).symm _ _ ?_
  intro b
  change (if q b=y+t then f b else 0) = if q (b-v)=y then f (b-v) else 0
  have hiff : q b=y+t ↔ q (b-v)=y := by
    rw [map_sub,hqv]
    exact eq_sub_iff_add_eq.symm
  have hfv : f (b-v)=f b := by
    have hh := hf (b-v) v hv
    simpa using hh.symm
  rw [hiff,hfv]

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
      rw [← QuotientAddGroup.ker_mk']
      exact hi
    change QuotientAddGroup.mk' (periodicFunctions (reducePlane p k))
      (subgroupAverage (directionLine i) f)=0
    have hAvg : subgroupAverage (directionLine i) f ∈ periodicFunctions (reducePlane p k) := by
      intro a t ht
      rw [← chartLinearHom_ker i,← cyclicFiberPush_equals_average,← cyclicFiberPush_equals_average]
      change cyclicFiberPush (chartLinear i) f (chartLinearHom i (a+t)) =
        cyclicFiberPush (chartLinear i) f (chartLinearHom i a)
      rw [map_add]
      exact hper (chartLinearHom i a) (chartLinearHom i t) (chartLinear_reduce_zero p k i t ht)
    rw [← QuotientAddGroup.ker_mk'] at hAvg
    exact hAvg
  · intro hf
    change signedScalarQProjection p k f=0
    funext i
    change QuotientAddGroup.mk' (periodicFunctions (reduceRing p k).toAddMonoidHom)
      (cyclicFiberPush (chartLinear i) f)=0
    have hi := cyclicFiberPush_periodic_of_grid p k i f hf
    rw [← QuotientAddGroup.ker_mk'] at hi
    exact hi

#print axioms signedScalarQProjection_ker

end BurnsideRankTwo
