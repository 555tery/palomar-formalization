module

public import BurnsideRankTwo.CyclicQuotient

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

def cyclicStepSum (n r : ℕ) : (ZMod n → ℤ) →+ (ZMod n → ℤ) where
  toFun f x := ∑ i ∈ Finset.range r, f (x+(i : ZMod n))
  map_zero' := by funext x; simp
  map_add' f g := by funext x; simp [Finset.sum_add_distrib]

def cyclicStepDifference (n r : ℕ) : (ZMod n → ℤ) →+ (ZMod n → ℤ) where
  toFun f x := f (x+(r : ZMod n))-f x
  map_zero' := by funext x; simp
  map_add' f g := by
    funext x
    change f (x+(r : ZMod n))+g (x+(r : ZMod n))-(f x+g x)=
      (f (x+(r : ZMod n))-f x)+(g (x+(r : ZMod n))-g x)
    ring

theorem cyclicStepDifference_factor (n r : ℕ) :
    (cyclicDifference n).comp (cyclicStepSum n r)=cyclicStepDifference n r := by
  ext f x
  change (∑ i ∈ Finset.range r, f (x+1+(i : ZMod n))) -
     (∑ i ∈ Finset.range r, f (x+(i : ZMod n)))=f (x+(r : ZMod n))-f x
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Nat.cast_succ]
    rw [show x+1+(r : ZMod n)=x+((r : ZMod n)+1) by abel]
    linarith

theorem cyclicStepSum_preserves {B : Type*} [AddCommGroup B]
    (n r : ℕ) (q : ZMod n →+ B) (f : ZMod n → ℤ)
    (hf : f ∈ periodicFunctions q) :
    cyclicStepSum n r f ∈ periodicFunctions q := by
  intro x t ht
  change (∑ i ∈ Finset.range r, f (x+t+(i : ZMod n))) =
    ∑ i ∈ Finset.range r, f (x+(i : ZMod n))
  apply Finset.sum_congr rfl
  intro i _
  rw [show x+t+(i : ZMod n)=x+(i : ZMod n)+t by abel,hf _ t ht]

theorem cyclicStepDifference_preserves {B : Type*} [AddCommGroup B]
    (n r : ℕ) (q : ZMod n →+ B) (f : ZMod n → ℤ)
    (hf : f ∈ periodicFunctions q) :
    cyclicStepDifference n r f ∈ periodicFunctions q := by
  rw [← cyclicStepDifference_factor]
  exact cyclicDifference_preserves _ q _ (cyclicStepSum_preserves _ _ q _ hf)

def cyclicQuotientStepSum {B : Type*} [AddCommGroup B]
    (n r : ℕ) (q : ZMod n →+ B) :
    ((ZMod n → ℤ) ⧸ periodicFunctions q) →+ ((ZMod n → ℤ) ⧸ periodicFunctions q) :=
  QuotientAddGroup.map (periodicFunctions q) (periodicFunctions q) (cyclicStepSum n r)
    (fun f hf => cyclicStepSum_preserves n r q f hf)

def cyclicQuotientStepDifference {B : Type*} [AddCommGroup B]
    (n r : ℕ) (q : ZMod n →+ B) :
    ((ZMod n → ℤ) ⧸ periodicFunctions q) →+ ((ZMod n → ℤ) ⧸ periodicFunctions q) :=
  QuotientAddGroup.map (periodicFunctions q) (periodicFunctions q) (cyclicStepDifference n r)
    (fun f hf => cyclicStepDifference_preserves n r q f hf)

theorem cyclicQuotientStepDifference_factor {B : Type*} [AddCommGroup B]
    (n r : ℕ) (q : ZMod n →+ B) :
    (cyclicQuotientDifference n q).comp (cyclicQuotientStepSum n r q)=
      cyclicQuotientStepDifference n r q := by
  ext x
  obtain ⟨f,rfl⟩ := QuotientAddGroup.mk'_surjective (periodicFunctions q) x
  change QuotientAddGroup.mk' (periodicFunctions q) ((cyclicDifference n).comp (cyclicStepSum n r) f)=
    QuotientAddGroup.mk' (periodicFunctions q) (cyclicStepDifference n r f)
  rw [cyclicStepDifference_factor]

theorem cyclicQuotientBoundaryKernel {B : Type*} [AddCommGroup B]
    (n r : ℕ) [NeZero n] (q : ZMod n →+ B)
    (x y : ((ZMod n → ℤ) ⧸ periodicFunctions q)) :
    cyclicQuotientStepDifference n r q x+cyclicQuotientDifference n q y=0 ↔
      y=-(cyclicQuotientStepSum n r q x) := by
  rw [← cyclicQuotientStepDifference_factor]
  change cyclicQuotientDifference n q (cyclicQuotientStepSum n r q x)+
      cyclicQuotientDifference n q y=0 ↔ _
  rw [← map_add, ← (cyclicQuotientDifference n q).map_zero,
    (cyclicQuotientDifference_injective n q).eq_iff]
  constructor <;> intro h
  · calc
      y = y + cyclicQuotientStepSum n r q x - cyclicQuotientStepSum n r q x := by abel
      _ = 0 - cyclicQuotientStepSum n r q x := by rw [add_comm y, h]
      _ = _ := zero_sub _
  · simp [h]

#print axioms cyclicQuotientBoundaryKernel

end BurnsideRankTwo
