module

public import BurnsideRankTwo.RankTwoProjectionFibers
public import BurnsideRankTwo.UniformMapIndex
public import BurnsideRankTwo.ScalarTrace

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem scalarPull_range (p k : ℕ) [Fact p.Prime] :
    (scalarPull p k).range = directionSum (directionLine (R := ZMod (p^(k+1)))) := by
  classical
  ext f
  constructor
  · rintro ⟨g,rfl⟩
    refine ⟨fun i a => g (i,directionCoord i a),?_ ,?_⟩
    · intro i
      rw [← directionCoord_ker]
      exact pullInvariant (directionCoord i) (fun c => g (i,c))
    · funext a
      simp only [Finset.sum_apply] <;> rfl
  · rintro ⟨g,hg,rfl⟩
    have hex (i : Direction p k) : ∃ v : ZMod (p^(k+1)) → ℤ,
        periodicPullback (directionCoord i) v = g i := by
      have hh : g i ∈ periodicFunctions (directionCoord i) := by
        intro a t ht
        exact hg i a t ((directionCoord_ker i) ▸ (show t ∈ (directionCoord i).ker from ht))
      rw [← pullback_range (directionCoord i) (directionCoord_surjective i)] at hh
      exact hh
    choose v hv using hex
    refine ⟨fun x => v x.1 x.2,?_⟩
    funext a
    change (∑ i : Direction p k, v i (directionCoord i a)) = _
    simp only [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact congrFun (hv i) a

theorem scalarPull_constant (p k : ℕ) [Fact p.Prime] (g : ScalarDirectionArrays p k)
    (hg : ∀ x y, reduceDirectionArray p k x = reduceDirectionArray p k y → g x=g y) :
    ∀ x y, reducePlane p k x=reducePlane p k y →
      scalarPull p k g x=scalarPull p k g y := by
  classical
  intro x y he
  apply Finset.sum_congr rfl
  intro i _
  apply hg
  change (i,reduceRing p k (directionCoord i x)) = (i,reduceRing p k (directionCoord i y))
  apply Prod.ext
  · rfl
  · rw [directionCoord_commutes,directionCoord_commutes,he]

theorem scalarPush_constant (p k : ℕ) [Fact p.Prime] (f : ScalarPlane p k → ℤ)
    (hf : ∀ x y, reducePlane p k x=reducePlane p k y → f x=f y) :
    ∀ x y, reduceDirectionArray p k x = reduceDirectionArray p k y →
      scalarPush p k f x=scalarPush p k f y := by
  classical
  have hh := (invariant_iff_constant_fiber (reducePlane p k) f).mpr hf
  have hc (i : Direction p k) :
      InvariantUnder (reduceRing p k).toAddMonoidHom.ker (pushAlong (directionCoord i) f) := by
    intro c t ht
    obtain ⟨a,rfl⟩ := directionCoord_surjective i c
    obtain ⟨u,hu,rfl⟩ := directionCoord_lift_kernel p k i t ht
    rw [← map_add,pushAlong_average,pushAlong_average]
    exact average_invariant_other (directionCoord i).ker (reducePlane p k).ker f hh a u hu
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  have hij := congrArg Prod.fst he
  change i=j at hij
  subst j
  exact (invariant_iff_constant_fiber (reduceRing p k).toAddMonoidHom
    (pushAlong (directionCoord i) f)).mp (hc i) x y (congrArg Prod.snd he)

theorem scalarPushPull_constant (p k : ℕ) [Fact p.Prime]
    (g : ScalarDirectionArrays p k) :
    ∀ x y, reduceDirectionArray p k x = reduceDirectionArray p k y →
      scalarPush p k (scalarPull p k g) x - ((p^(k+1) : ℕ) : ℤ)*g x =
      scalarPush p k (scalarPull p k g) y - ((p^(k+1) : ℕ) : ℤ)*g y := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  have hij := congrArg Prod.fst he
  change i=j at hij
  subst j
  exact (invariant_iff_constant_fiber (reduceRing p k).toAddMonoidHom _).mp
    (scalarPushPull_periodic p k g i) x y (congrArg Prod.snd he)

theorem scalarPullPush_periodic (p k : ℕ) [Fact p.Prime]
    (f : ScalarPlane p k → ℤ) :
    InvariantUnder (reducePlane p k).ker
      (fun a => scalarPull p k (scalarPush p k f) a - ((p^(k+1) : ℕ) : ℤ)*f a) := by
  apply scalarPullPush_periodic_of_trace p k f (traceResidual p k)
  · rw [← deepestPlane_eq_ker p k Fact.out]
    exact traceResidual_periodic p k
  · exact rank_two_trace_identity p k

/-- The primitive scalar lattice index of research log 55, §5. The common
periodic kernel of the orthogonal projection is divided out integrally; the
transpose determinant identity computes exactly the same projected index as
the covolume calculation. Here the upper exponent is `k+1` and `m=p^k`. -/
set_option maxHeartbeats 1000000 in
theorem scalarTop_index (p k : ℕ) [Fact p.Prime] :
    ∃ t : ℕ,
      ((directionSum (directionLine (R := ZMod (p^(k+1))))) ⊔
        periodicFunctions (reducePlane p k)).index = p^t ∧
      2*t + (p+1)*(p^k)^2 = (k+1)*((p^k)^2*(p^2-1)) + 2*(p^k)^2 := by
  classical
  let B := ZMod (p^k) × ZMod (p^k)
  let C := Direction p k × ZMod (p^k)
  let d := p^2-1
  let e := p-1
  let m := p^k
  have hp : p.Prime := Fact.out
  have hp2 := hp.two_le
  have hpSq : 1 < p^2 := by nlinarith
  have hd : 0 < d := Nat.sub_pos_of_lt hpSq
  have he : 0 < e := Nat.sub_pos_of_lt hp.one_lt
  have hdp : d+1 = p^2 := Nat.sub_add_cancel hpSq.le
  have hep : e+1 = p := Nat.sub_add_cancel hp.pos
  have hB : Fintype.card B = m^2 := by simp [B,m,Fintype.card_prod,ZMod.card,pow_two]
  have hC : Fintype.card C = (p+1)*m^2 := by
    have hh : Fintype.card (Direction p k) = (p+1)*p^k := by
      rw [← Nat.card_eq_fintype_card,normalized_direction_count p k hp]
    change Fintype.card (Direction p k × ZMod (p^k)) = _
    rw [Fintype.card_prod,hh,ZMod.card]
    dsimp [m]
    ring
  have hde : d = (p+1)*e := by
    dsimp [d,e]
    rw [Nat.mul_sub_left_distrib]
    simp only [Nat.mul_one, pow_two, Nat.add_mul, Nat.one_mul]
    omega
  have same : B × Fin d ≃ C × Fin e := Fintype.equivOfCardEq (by
    calc
      Fintype.card (B × Fin d) = Fintype.card B*d := by rw [Fintype.card_prod,Fintype.card_fin]
      _ = Fintype.card C*e := by rw [hB,hC,hde]; ring
      _ = Fintype.card (C × Fin e) := by
        have h := Fintype.card_prod C (Fin e)
        rw [Fintype.card_fin] at h
        exact h.symm)
  have hr (b : B) : Nat.card {a // reducePlane p k a=b} = d+1 := by
    rw [scalarPlane_fiber_card p k hp,hdp]
  have hs (c : C) : Nat.card {a // reduceDirectionArray p k a=c} = e+1 := by
    rw [scalarDirection_fiber_card p k hp,hep]
  have hu : (d+1)^Fintype.card B = p^(2*m^2) := by rw [hdp,hB,pow_mul]
  have hv : (e+1)^Fintype.card C = p^((p+1)*m^2) := by rw [hep,hC]
  let R := coordReindex (uniformFiberEquiv (reducePlane p k) (d+1) hr)
  let S := coordReindex (uniformFiberEquiv (reduceDirectionArray p k) (e+1) hs)
  let Jr : FullFiber C e →+ FullFiber B d :=
    R.symm.toAddMonoidHom.comp ((scalarPull p k).comp S.toAddMonoidHom)
  obtain ⟨t,ht,hex⟩ := uniformMapIndex (reducePlane p k) (reduceDirectionArray p k)
    d e hd he hr hs same (scalarPush p k) (scalarPull p k)
    p (k+1) (2*m^2) ((p+1)*m^2) hp
    (scalarPush_constant p k) (scalarPull_constant p k) (scalarPull_zero_fiberwise p k)
    (scalarPushPull_constant p k) (scalarProjection_adj p k) hu hv
  change (quotientFiberMap C B e d Jr).range.index = p^t at ht
  let proj : (ScalarPlane p k → ℤ) →+ QuotFiber B d :=
    (fiberDiff B d).comp R.symm.toAddMonoidHom
  have hsurj : Function.Surjective proj :=
    (fiberDiff_surjective B d).comp R.symm.surjective
  have hker : proj.ker = periodicFunctions (reducePlane p k) := by
    ext f
    change fiberDiff B d (R.symm f) = 0 ↔ InvariantUnder (reducePlane p k).ker f
    exact (uniformFiber_diff_iff (reducePlane p k) d hr f).trans
      (invariant_iff_constant_fiber (reducePlane p k) f).symm
  have hJr : ∀ z, fiberDiff C e z = 0 → fiberDiff B d (Jr z) = 0 := by
    intro z hz
    have hh := (uniformFiber_diff_iff (reduceDirectionArray p k) e hs (S z)).mp
      (by change fiberDiff C e (S.symm (S z)) = 0; rwa [LinearEquiv.symm_apply_apply])
    exact (uniformFiber_diff_iff (reducePlane p k) d hr (scalarPull p k (S z))).mpr
      (scalarPull_constant p k _ hh)
  have hrange : (quotientFiberMap C B e d Jr).range = (scalarPull p k).range.map proj := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨scalarPull p k (S (fiberSection C e y)), ⟨_,rfl⟩, rfl⟩
    · rintro ⟨_,⟨g,rfl⟩,rfl⟩
      refine ⟨fiberDiff C e (S.symm g),?_⟩
      rw [quotientFiberMap_descends C B e d Jr hJr]
      change fiberDiff B d (R.symm (scalarPull p k (S (S.symm g)))) =
        fiberDiff B d (R.symm (scalarPull p k g))
      rw [LinearEquiv.apply_symm_apply]
  rw [hrange,scalarPull_range,AddSubgroup.index_map,proj.range_eq_top_of_surjective hsurj,
    AddSubgroup.index_top,mul_one,hker] at ht
  refine ⟨t,ht,?_⟩
  rw [hB] at hex
  exact hex

#print axioms scalarTop_index

end BurnsideRankTwo
