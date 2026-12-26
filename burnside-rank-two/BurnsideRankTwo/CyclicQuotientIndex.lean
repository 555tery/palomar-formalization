module

public import BurnsideRankTwo.CyclicQuotient

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

def cyclicReduction (p m : ℕ) : ZMod (p*m) →+ ZMod m :=
  (ZMod.castHom (show m ∣ p*m from ⟨p,by ring⟩) (ZMod m)).toAddMonoidHom

theorem cyclicReduction_surjective (p m : ℕ) :
    Function.Surjective (cyclicReduction p m) :=
  ZMod.castHom_surjective (show m ∣ p*m from ⟨p,by ring⟩)

theorem cyclic_fiber_eq_card_ker {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (q : A →+ B) (hq : Function.Surjective q) (b : B) :
    Nat.card {a : A // q a=b}=Nat.card q.ker := by
  obtain ⟨x,hx⟩ := hq b
  let e : q.ker ≃ {a : A // q a=b} :=
    { toFun := fun u => ⟨x+u.val,by rw [map_add,hx,show q u.val=0 from u.property,add_zero]⟩
      invFun := fun u => ⟨u.val-x,by change q (u.val-x)=0; rw [map_sub,u.property,hx,sub_self]⟩
      left_inv := fun u => Subtype.ext (by change x+u.val-x=u.val; abel)
      right_inv := fun u => Subtype.ext (by change x+(u.val-x)=u.val; abel) }
  exact Nat.card_congr e.symm

theorem cyclicReduction_fiber_card (p m : ℕ) [NeZero (p*m)] [NeZero m] (b : ZMod m) :
    Nat.card {a : ZMod (p*m) // cyclicReduction p m a=b}=p := by
  have he := AddSubgroup.card_ker_mul_card_of_surjective (f := cyclicReduction p m)
    (cyclicReduction_surjective p m)
  have hc : Nat.card (ZMod m)=m := by rw [Nat.card_eq_fintype_card,ZMod.card]
  have hd : Nat.card (ZMod (p*m))=p*m := by rw [Nat.card_eq_fintype_card,ZMod.card]
  rw [hc,hd] at he
  rw [cyclic_fiber_eq_card_ker (cyclicReduction p m) (cyclicReduction_surjective p m)]
  exact Nat.eq_of_mul_eq_mul_right (NeZero.pos m) he

theorem cyclicAugmentation_pullback_uniform (n m p : ℕ) [NeZero n] [NeZero m]
    (q : ZMod n →+ ZMod m)
    (hfiber : ∀ b : ZMod m, Nat.card {a : ZMod n // q a=b}=p)
    (g : ZMod m → ℤ) :
    cyclicAugmentation n (periodicPullback q g)=
      (p : ℤ)*cyclicAugmentation m g := by
  classical
  change (∑ a : ZMod n, g (q a))=(p : ℤ)*∑ b : ZMod m, g b
  rw [← Fintype.sum_fiberwise' q g,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,
    hfiber b,nsmul_eq_mul]

theorem cyclicPeriodic_augmentation_image_uniform (n m p : ℕ) [NeZero n] [NeZero m]
    (q : ZMod n →+ ZMod m) (hq : Function.Surjective q)
    (hfiber : ∀ b : ZMod m, Nat.card {a : ZMod n // q a=b}=p) :
    (periodicFunctions q).map (cyclicAugmentation n)=
      AddSubgroup.zmultiples (p : ℤ) := by
  ext z
  constructor
  · rintro ⟨f,hf,rfl⟩
    rw [← pullback_range q hq] at hf
    obtain ⟨g,rfl⟩ := hf
    rw [cyclicAugmentation_pullback_uniform n m p q hfiber,Int.mem_zmultiples_iff]
    exact dvd_mul_right _ _
  · intro hz
    rw [Int.mem_zmultiples_iff] at hz
    obtain ⟨a,rfl⟩ := hz
    obtain ⟨g,hg⟩ := cyclicAugmentation_surjective m a
    refine ⟨periodicPullback q g,?_,?_⟩
    · rw [← pullback_range q hq]
      exact ⟨g,rfl⟩
    · rw [cyclicAugmentation_pullback_uniform n m p q hfiber,hg]

theorem cyclicAugmentation_pullback (p m : ℕ) [NeZero (p*m)] [NeZero m] (g : ZMod m → ℤ) :
    cyclicAugmentation (p*m) (periodicPullback (cyclicReduction p m) g)=
      (p : ℤ)*cyclicAugmentation m g :=
  cyclicAugmentation_pullback_uniform (p*m) m p (cyclicReduction p m)
    (cyclicReduction_fiber_card p m) g

theorem cyclicPeriodic_augmentation_image (p m : ℕ) [NeZero (p*m)] [NeZero m] :
    (periodicFunctions (cyclicReduction p m)).map (cyclicAugmentation (p*m))=
      AddSubgroup.zmultiples (p : ℤ) :=
  cyclicPeriodic_augmentation_image_uniform (p*m) m p (cyclicReduction p m)
    (cyclicReduction_surjective p m) (cyclicReduction_fiber_card p m)

theorem cyclicQuotientDifference_range {B : Type*} [AddCommGroup B]
    (n : ℕ) (q : ZMod n →+ B) :
    (cyclicQuotientDifference n q).range =
      (cyclicDifference n).range.map (QuotientAddGroup.mk' (periodicFunctions q)) := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨f,rfl⟩ := QuotientAddGroup.mk'_surjective (periodicFunctions q) x
    exact ⟨cyclicDifference n f,⟨f,rfl⟩,rfl⟩
  · rintro ⟨_,⟨f,rfl⟩,rfl⟩
    exact ⟨QuotientAddGroup.mk' (periodicFunctions q) f,rfl⟩

theorem cyclicQuotientDifference_index_uniform (n m p : ℕ) [NeZero n] [NeZero m]
    (q : ZMod n →+ ZMod m) (hq : Function.Surjective q)
    (hfiber : ∀ b : ZMod m, Nat.card {a : ZMod n // q a=b}=p) :
    (cyclicQuotientDifference n q).range.index=p := by
  rw [cyclicQuotientDifference_range,AddSubgroup.index_map,
    QuotientAddGroup.ker_mk', (QuotientAddGroup.mk' (periodicFunctions q)).range_eq_top_of_surjective
      (QuotientAddGroup.mk'_surjective _),AddSubgroup.index_top,mul_one,cyclicDifference_range,sup_comm]
  have hp := congrArg AddSubgroup.index
    (cyclicPeriodic_augmentation_image_uniform n m p q hq hfiber)
  rw [AddSubgroup.index_map,(cyclicAugmentation n).range_eq_top_of_surjective
    (cyclicAugmentation_surjective _),AddSubgroup.index_top,mul_one,
    Int.index_zmultiples,Int.natAbs_natCast] at hp
  exact hp

theorem cyclicQuotientDifference_index (p m : ℕ) [NeZero (p*m)] [NeZero m] :
    (cyclicQuotientDifference (p*m) (cyclicReduction p m)).range.index=p :=
  cyclicQuotientDifference_index_uniform (p*m) m p (cyclicReduction p m)
    (cyclicReduction_surjective p m) (cyclicReduction_fiber_card p m)

#print axioms cyclicPeriodic_augmentation_image
#print axioms cyclicQuotientDifference_index

end BurnsideRankTwo
