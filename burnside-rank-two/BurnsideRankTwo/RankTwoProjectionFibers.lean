module

public import BurnsideRankTwo.RankTwoProjection
public import BurnsideRankTwo.RestrictedFiberSums

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

def planeFiberEquiv (p k : ℕ)
    (b : ZMod (p^k) × ZMod (p^k)) :
    {a : ScalarPlane p k // reducePlane p k a=b} ≃
      {x // reduceRing p k x=b.1} × {y // reduceRing p k y=b.2} where
  toFun a := (⟨a.val.1, congrArg Prod.fst a.property⟩,
    ⟨a.val.2, congrArg Prod.snd a.property⟩)
  invFun x := ⟨(x.1.val,x.2.val), Prod.ext x.1.property x.2.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

theorem scalarPlane_fiber_card (p k : ℕ) (hp : p.Prime)
    (b : ZMod (p^k) × ZMod (p^k)) :
    Nat.card {a : ScalarPlane p k // reducePlane p k a=b} = p^2 := by
  rw [Nat.card_congr (planeFiberEquiv p k b),Nat.card_prod,
    reduction_fiber_card p k hp,reduction_fiber_card p k hp,pow_two]

def reduceDirectionArray (p k : ℕ) :
    Direction p k × ZMod (p^(k+1)) → Direction p k × ZMod (p^k) :=
  fun x => (x.1,reduceRing p k x.2)

def directionArrayFiberEquiv (p k : ℕ) (b : Direction p k × ZMod (p^k)) :
    {a // reduceDirectionArray p k a=b} ≃ {x // reduceRing p k x=b.2} where
  toFun a := ⟨a.val.2,congrArg Prod.snd a.property⟩
  invFun x := ⟨(b.1,x.val),Prod.ext rfl x.property⟩
  left_inv a := Subtype.ext (Prod.ext (congrArg Prod.fst a.property).symm rfl)
  right_inv _ := Subtype.ext rfl

theorem scalarDirection_fiber_card (p k : ℕ) (hp : p.Prime)
    (b : Direction p k × ZMod (p^k)) :
    Nat.card {a // reduceDirectionArray p k a=b} = p :=
  (Nat.card_congr (directionArrayFiberEquiv p k b)).trans (reduction_fiber_card p k hp b.2)

theorem directionRestricted_fiber_card (p k : ℕ) (hp : p.Prime)
    (i : Direction p k) (b : ZMod (p^k) × ZMod (p^k))
    (w : ZMod (p^(k+1)))
    (hw : reduceRing p k w = reducedCoord p k i b) :
    Nat.card {a : ScalarPlane p k // reducePlane p k a=b ∧ directionCoord i a=w} = p := by
  rcases i with c|c
  · change reduceRing p k w = b.2 - reduceRing p k c * b.1 at hw
    let e : {a : ScalarPlane p k // reducePlane p k a=b ∧ directionCoord (Sum.inl c) a=w}
        ≃ {x // reduceRing p k x=b.1} :=
      { toFun := fun a => ⟨a.val.1,congrArg Prod.fst a.property.1⟩
        invFun := fun x => ⟨(x.val,w+c*x.val), by
          constructor
          · apply Prod.ext
            · exact x.property
            · change reduceRing p k (w+c*x.val)=b.2
              rw [map_add,map_mul,x.property,hw]
              ring
          · change w+c*x.val-c*x.val=w
            ring⟩
        left_inv := fun a => Subtype.ext (Prod.ext rfl
          ((sub_eq_iff_eq_add.mp a.property.2).symm))
        right_inv := fun _ => Subtype.ext rfl }
    exact (Nat.card_congr e).trans (reduction_fiber_card p k hp b.1)
  · change reduceRing p k w = b.1 - reduceRing p k c.val * b.2 at hw
    let e : {a : ScalarPlane p k // reducePlane p k a=b ∧ directionCoord (Sum.inr c) a=w}
        ≃ {x // reduceRing p k x=b.2} :=
      { toFun := fun a => ⟨a.val.2,congrArg Prod.snd a.property.1⟩
        invFun := fun x => ⟨(w+c.val*x.val,x.val), by
          constructor
          · apply Prod.ext
            · change reduceRing p k (w+c.val*x.val)=b.1
              rw [map_add,map_mul,x.property,hw]
              ring
            · exact x.property
          · change w+c.val*x.val-c.val*x.val=w
            ring⟩
        left_inv := fun a => Subtype.ext (Prod.ext
          ((sub_eq_iff_eq_add.mp a.property.2).symm) rfl)
        right_inv := fun _ => Subtype.ext rfl }
    exact (Nat.card_congr e).trans (reduction_fiber_card p k hp b.2)

theorem reduceDirectionArray_push_component (p k : ℕ) [Fact p.Prime]
    (g : ScalarDirectionArrays p k) (i : Direction p k) (c : ZMod (p^k)) :
    pushAlong (reduceDirectionArray p k) g (i,c) =
      pushAlong (reduceRing p k) (fun w => g (i,w)) c := by
  classical
  rw [pushAlong_eq_fiber_sum,pushAlong_eq_fiber_sum]
  refine Fintype.sum_equiv (directionArrayFiberEquiv p k (i,c)) _ _ ?_
  intro a
  change g a.val = g (i,a.val.2)
  have hi : a.val.1 = i := congrArg Prod.fst a.property
  exact congrArg g (Prod.ext hi rfl)

theorem scalarPull_zero_fiberwise (p k : ℕ) [Fact p.Prime]
    (g : ScalarDirectionArrays p k)
    (hg : pushAlong (reduceDirectionArray p k) g = 0) :
    pushAlong (reducePlane p k) (scalarPull p k g) = 0 := by
  classical
  apply pullAll_zero_fiberwise (reducePlane p k) (reduceRing p k)
    (fun i a => directionCoord i a) (fun i a => reducedCoord p k i a)
    (directionCoord_commutes p k) p (directionRestricted_fiber_card p k Fact.out) g
  intro i c
  rw [← reduceDirectionArray_push_component p k g i c, hg] <;> rfl

end BurnsideRankTwo
