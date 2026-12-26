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
  apply AddMonoidHom.ext
  intro x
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

def cyclicQuotientBoundary {B : Type*} [AddCommGroup B]
    (n r : ℕ) (q : ZMod n →+ B) :
    (((ZMod n → ℤ) ⧸ periodicFunctions q) × ((ZMod n → ℤ) ⧸ periodicFunctions q)) →+
      ((ZMod n → ℤ) ⧸ periodicFunctions q) where
  toFun z := cyclicQuotientStepDifference n r q z.1+cyclicQuotientDifference n q z.2
  map_zero' := by simp
  map_add' x y := by
    change cyclicQuotientStepDifference n r q (x.1+y.1)+
      cyclicQuotientDifference n q (x.2+y.2)=_
    rw [map_add,map_add]
    change _=(cyclicQuotientStepDifference n r q x.1+cyclicQuotientDifference n q x.2)+
      (cyclicQuotientStepDifference n r q y.1+cyclicQuotientDifference n q y.2)
    abel

theorem cyclicQuotientBoundary_range {B : Type*} [AddCommGroup B]
    (n r : ℕ) (q : ZMod n →+ B) :
    (cyclicQuotientBoundary n r q).range=(cyclicQuotientDifference n q).range := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨cyclicQuotientStepSum n r q x.1+x.2,?_⟩
    change cyclicQuotientDifference n q (cyclicQuotientStepSum n r q x.1+x.2)=
      cyclicQuotientStepDifference n r q x.1+cyclicQuotientDifference n q x.2
    rw [map_add, ← cyclicQuotientStepDifference_factor]
    rfl
  · rintro ⟨y,rfl⟩
    refine ⟨(0,y),?_⟩
    change cyclicQuotientStepDifference n r q 0+cyclicQuotientDifference n q y=_
    rw [map_zero,zero_add]

noncomputable def cyclicQuotientBoundaryKernelEquiv {B : Type*} [AddCommGroup B]
    (n r : ℕ) [NeZero n] (q : ZMod n →+ B) :
    (cyclicQuotientBoundary n r q).ker ≃+ ((ZMod n → ℤ) ⧸ periodicFunctions q) where
  toFun z := z.val.1
  invFun x := ⟨(x,-cyclicQuotientStepSum n r q x),by
    change cyclicQuotientStepDifference n r q x+
      cyclicQuotientDifference n q (-cyclicQuotientStepSum n r q x)=0
    exact (cyclicQuotientBoundaryKernel n r q x _).2 rfl⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have h : cyclicQuotientStepDifference n r q z.val.1+
          cyclicQuotientDifference n q z.val.2=0 := z.property
      exact ((cyclicQuotientBoundaryKernel n r q z.val.1 z.val.2).1 h).symm
  right_inv _ := rfl
  map_add' _ _ := rfl

#print axioms cyclicQuotientBoundary_range
#print axioms cyclicQuotientBoundaryKernelEquiv

#print axioms cyclicQuotientBoundaryKernel

end BurnsideRankTwo
