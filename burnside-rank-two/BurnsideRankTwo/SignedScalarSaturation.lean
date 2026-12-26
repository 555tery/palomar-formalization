module

public import BurnsideRankTwo.SignedProjectionKernel
public import BurnsideRankTwo.RankTwoScalarIndex
public import BurnsideRankTwo.PrimePeriodicGraph
public import BurnsideRankTwo.PrimeIndex

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

noncomputable def signedDirectionQuotient (p k : ℕ) [Fact p.Prime] :
    ScalarDirectionArrays p k →+ (Chart (p^(k+1)) → RootCyclicQ p k) where
  toFun g i := QuotientAddGroup.mk' _ (fun c => g (i,c))
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp

theorem signedDirectionQuotient_surjective (p k : ℕ) [Fact p.Prime] :
    Function.Surjective (signedDirectionQuotient p k) := by
  intro F
  have he (i : Chart (p^(k+1))) : ∃ f : ZMod (p^(k+1)) → ℤ,
      QuotientAddGroup.mk' (periodicFunctions (reduceRing p k).toAddMonoidHom) f=F i :=
    QuotientAddGroup.mk'_surjective _ _
  choose f hf using he
  refine ⟨fun z => f z.1 z.2,?_⟩
  funext i
  exact hf i

theorem signedScalarQProjection_scalarPull (p k : ℕ) [Fact p.Prime]
    (g : ScalarDirectionArrays p k) :
    signedScalarQProjection p k (scalarPull p k g) =
      p^(k+1) • signedDirectionQuotient p k g := by
  classical
  funext i
  change QuotientAddGroup.mk' _ (cyclicFiberPush (chartLinear i) (scalarPull p k g)) =
    p^(k+1) • QuotientAddGroup.mk' _ (fun c => g (i,c))
  rw [cyclicFiberPush_eq_pushAlong,← map_nsmul,← sub_eq_zero,← map_sub]
  have hper : pushAlong (directionCoord i) (scalarPull p k g) -
      p^(k+1) • (fun c => g (i,c)) ∈
        periodicFunctions (reduceRing p k).toAddMonoidHom := by
    change InvariantUnder (reduceRing p k).toAddMonoidHom.ker
      (pushAlong (directionCoord i) (scalarPull p k g) -
        p^(k+1) • (fun c => g (i,c)))
    convert scalarPushPull_periodic p k g i using 1
    funext c
    simp [Pi.sub_apply,Pi.smul_apply,nsmul_eq_mul,scalarPush,pushAll]
  rw [← QuotientAddGroup.ker_mk' (periodicFunctions (reduceRing p k).toAddMonoidHom)] at hper
  exact hper

theorem signedScalarQ_saturation (p k : ℕ) [Fact p.Prime]
    (F : Chart (p^(k+1)) → RootCyclicQ p k) :
    F ∈ (directionSum (directionLine (R := ZMod (p^(k+1))))).map (signedScalarQProjection p k)
    ↔ ∃ V : Chart (p^(k+1)) → RootCyclicQ p k, p^(k+1) • V=F := by
  rw [← scalarPull_range p k]
  constructor
  · rintro ⟨_,⟨g,rfl⟩,rfl⟩
    exact ⟨signedDirectionQuotient p k g,(signedScalarQProjection_scalarPull p k g).symm⟩
  · rintro ⟨V,rfl⟩
    obtain ⟨g,rfl⟩ := signedDirectionQuotient_surjective p k V
    exact ⟨scalarPull p k g,⟨g,rfl⟩,signedScalarQProjection_scalarPull p k g⟩

theorem signedScalarQ_directionSum_relIndex (p k : ℕ) [Fact p.Prime] :
    ((directionSum (directionLine (R := ZMod (p^(k+1))))).map (signedScalarQProjection p k)).relIndex
        (signedScalarQProjection p k).range =
      (directionSum (directionLine (R := ZMod (p^(k+1)))) ⊔
        periodicFunctions (reducePlane p k)).index := by
  rw [← AddSubgroup.map_top,
    ← AddSubgroup.relIndex_comap _ (signedScalarQProjection p k) ⊤,
    AddSubgroup.comap_map_eq,signedScalarQProjection_ker p k]
  rfl

theorem prime_signedScalarQ_index (p : ℕ) [Fact p.Prime] :
    ((directionSum (directionLine (R := ZMod (p^(0+1))))).map (signedScalarQProjection p 0)).relIndex
      (signedScalarQProjection p 0).range = p^(p*(p-1)/2) := by
  rw [signedScalarQ_directionSum_relIndex]
  have hp : periodicFunctions (reducePlane p 0) ≤
      directionSum (directionLine (R := ZMod (p^(0+1)))) := by
    intro f hf
    rw [prime_periodic_array_constant p f hf]
    apply AddSubgroup.zsmul_mem
    exact single_direction_mem directionLine (Sum.inl 0) 1 (by intro a t ht; rfl)
  rw [sup_eq_left.mpr hp]
  have hh : (directionSum (directionLine (R := ZMod p))).index = p^(p*(p-1)/2) := by
    rw [← primeLineLattice_eq_directionSum p]
    exact primeLineLattice_index p
  simpa only [Nat.zero_add,pow_one] using hh

#print axioms signedScalarQ_saturation
#print axioms signedScalarQ_directionSum_relIndex
#print axioms prime_signedScalarQ_index

end BurnsideRankTwo
