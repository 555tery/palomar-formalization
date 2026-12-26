module

public import BurnsideRankTwo.CosetProjection
public import BurnsideRankTwo.PrimePowerReduction
public import BurnsideRankTwo.ReductionFibers
public import BurnsideRankTwo.RankTwoNormCorrection

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable {R : Type*} [CommRing R]

def slopeCoord (c : R) : (R × R) →+ R where
  toFun v := v.2 - c*v.1
  map_zero' := by simp
  map_add' x y := by change x.2+y.2-c*(x.1+y.1) = _; ring

def verticalCoord (c : R) : (R × R) →+ R where
  toFun v := v.1 - c*v.2
  map_zero' := by simp
  map_add' x y := by change x.1+y.1-c*(x.2+y.2) = _; ring

def directionCoord (i : R ⊕ {c : R // ¬ IsUnit c}) : (R × R) →+ R :=
  match i with
  | Sum.inl c => slopeCoord c
  | Sum.inr c => verticalCoord c.val

theorem directionCoord_surjective (i : R ⊕ {c : R // ¬ IsUnit c}) :
    Function.Surjective (directionCoord i) := by
  rcases i with c|c
  · intro t
    exact ⟨(0,t), by simp [directionCoord,slopeCoord]⟩
  · intro t
    exact ⟨(t,0), by simp [directionCoord,verticalCoord]⟩

theorem directionCoord_ker (i : R ⊕ {c : R // ¬ IsUnit c}) :
    (directionCoord i).ker = directionLine i := by
  rcases i with c|c
  · ext v
    change v.2-c*v.1 = 0 ↔ v ∈ slopeLine c
    rw [sub_eq_zero,mem_slope]
  · ext v
    change v.1-c.val*v.2 = 0 ↔ v ∈ verticalLine c.val
    rw [sub_eq_zero,mem_vertical]

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

abbrev ScalarPlane (p k : ℕ) := ZMod (p^(k+1)) × ZMod (p^(k+1))
abbrev ScalarDirectionArrays (p k : ℕ) := Direction p k × ZMod (p^(k+1)) → ℤ

def reducedCoord (p k : ℕ) (i : Direction p k) :
    (ZMod (p^k) × ZMod (p^k)) →+ ZMod (p^k) :=
  match i with
  | Sum.inl c => slopeCoord (reduceRing p k c)
  | Sum.inr c => verticalCoord (reduceRing p k c.val)

theorem directionCoord_commutes (p k : ℕ) (i : Direction p k) (v : ScalarPlane p k) :
    reduceRing p k (directionCoord i v) = reducedCoord p k i (reducePlane p k v) := by
  rcases i with c|c
  · change reduceRing p k (v.2-c*v.1) = _
    rw [map_sub,map_mul]
    rfl
  · change reduceRing p k (v.1-c.val*v.2) = _
    rw [map_sub,map_mul]
    rfl

theorem directionCoord_lift_kernel (p k : ℕ) (i : Direction p k)
    (t : ZMod (p^(k+1))) (ht : t ∈ (reduceRing p k).toAddMonoidHom.ker) :
    ∃ u ∈ (reducePlane p k).ker, directionCoord i u = t := by
  rcases i with c|c
  · refine ⟨(0,t), ?_, by simp [directionCoord,slopeCoord]⟩
    change (reduceRing p k 0, reduceRing p k t) = (0,0)
    exact Prod.ext (map_zero _) ht
  · refine ⟨(t,0), ?_, by simp [directionCoord,verticalCoord]⟩
    change (reduceRing p k t, reduceRing p k 0) = (0,0)
    exact Prod.ext ht (map_zero _)

noncomputable def scalarPush (p k : ℕ) [Fact p.Prime] :
    (ScalarPlane p k → ℤ) →+ ScalarDirectionArrays p k := by
  classical
  exact pushAll (fun i a => directionCoord i a)

noncomputable def scalarPull (p k : ℕ) [Fact p.Prime] :
    ScalarDirectionArrays p k →+ (ScalarPlane p k → ℤ) := by
  classical
  exact pullAll (fun i a => directionCoord i a)

theorem scalarPushPull_periodic (p k : ℕ) [Fact p.Prime]
    (g : ScalarDirectionArrays p k) (i : Direction p k) :
    InvariantUnder (reduceRing p k).toAddMonoidHom.ker
      (fun c => scalarPush p k (scalarPull p k g) (i,c) -
        ((p^(k+1) : ℕ) : ℤ) * g (i,c)) := by
  classical
  apply pushAll_pullAll_periodic_component (reducePlane p k) (reduceRing p k).toAddMonoidHom
    (fun i : Direction p k => directionCoord i)
    directionCoord_surjective (directionCoord_lift_kernel p k)
  · intro i j hij
    rw [directionCoord_ker,directionCoord_ker,← deepestPlane_eq_ker p k Fact.out]
    exact deepestPlane_le_two_directions p k Fact.out i j hij
  · intro i
    rw [directionCoord_ker,direction_card,Nat.card_eq_fintype_card,ZMod.card]

theorem scalarPullPush_periodic_of_trace (p k : ℕ) [Fact p.Prime]
    (f : ScalarPlane p k → ℤ) (correction : ScalarPlane p k → ℤ)
    (hc : InvariantUnder (reducePlane p k).ker correction)
    (htrace : (∑ i : Direction p k, subgroupIndicator (directionLine i)) =
      ((p^(k+1) : ℕ) : ℤ) • subgroupIndicator ⊥ + correction) :
    InvariantUnder (reducePlane p k).ker
      (fun a => scalarPull p k (scalarPush p k f) a - ((p^(k+1) : ℕ) : ℤ)*f a) := by
  classical
  apply pullAll_pushAll_trace (reducePlane p k)
    (fun i : Direction p k => directionCoord i) _ correction hc
  simp only [directionCoord_ker]
  exact htrace

theorem scalarProjection_adj (p k : ℕ) [Fact p.Prime]
    (f : ScalarPlane p k → ℤ) (g : ScalarDirectionArrays p k) :
    (∑ x : Direction p k × ZMod (p^(k+1)), scalarPush p k f x * g x) =
      ∑ a : ScalarPlane p k, f a * scalarPull p k g a := by
  classical
  exact pushPull_adjoint (fun i a => directionCoord i a) f g

end BurnsideRankTwo
