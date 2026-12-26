module

public import BurnsideRankTwo.PeriodicTransfer

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

def cyclicDifference (n : ℕ) : (ZMod n → ℤ) →+ (ZMod n → ℤ) where
  toFun f x := f (x+1)-f x
  map_zero' := by funext x; simp
  map_add' f g := by funext x; change f (x+1)+g (x+1)-(f x+g x)=_ ; change _=(f (x+1)-f x)+(g (x+1)-g x); ring

theorem cyclicDifference_preserves {B : Type*} [AddCommGroup B]
    (n : ℕ) (q : ZMod n →+ B) (f : ZMod n → ℤ)
    (hf : f ∈ periodicFunctions q) :
    cyclicDifference n f ∈ periodicFunctions q := by
  intro x t ht
  change f (x+t+1)-f (x+t)=f (x+1)-f x
  rw [show x+t+1=x+1+t by abel, hf (x+1) t ht,hf x t ht]

theorem cyclicDifference_detects {B : Type*} [AddCommGroup B]
    (n : ℕ) [NeZero n] (q : ZMod n →+ B) (f : ZMod n → ℤ)
    (hf : cyclicDifference n f ∈ periodicFunctions q) :
    f ∈ periodicFunctions q := by
  intro x t ht
  let c : ℤ := f t - f 0
  have hstep (y : ZMod n) : f (y+1+t)-f (y+1)=f (y+t)-f y := by
    have hh := hf y t ht
    change f (y+t+1)-f (y+t)=f (y+1)-f y at hh
    rw [show y+t+1=y+1+t by abel] at hh
    omega
  have hconstNat (a : ℕ) :
      f ((a : ZMod n)+t)-f (a : ZMod n)=c := by
    induction a with
    | zero => simp [c]
    | succ a ih =>
      rw [Nat.cast_succ,hstep,ih]
  have hconst (y : ZMod n) : f (y+t)-f y=c := by
    obtain ⟨a,rfl⟩ := ZMod.natCast_zmod_surjective y
    exact hconstNat a
  have hiter (r : ℕ) : f (x+r • t)=f x+(r : ℤ)*c := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [succ_nsmul, ← add_assoc]
      have h := hconst (x+r • t)
      rw [ih] at h
      rw [Nat.cast_succ]
      linarith
  have hnt : n • t=0 := by
    simp [nsmul_eq_mul]
  have hn := hiter n
  rw [hnt,add_zero] at hn
  have hz : (n : ℤ)*c=0 := by linarith
  have hc : c=0 := (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast NeZero.ne n)
  have he := hconst x
  rw [hc] at he
  omega

theorem cyclicDifference_periodic_iff {B : Type*} [AddCommGroup B]
    (n : ℕ) [NeZero n] (q : ZMod n →+ B) (f : ZMod n → ℤ) :
    cyclicDifference n f ∈ periodicFunctions q ↔ f ∈ periodicFunctions q :=
  ⟨cyclicDifference_detects n q f,cyclicDifference_preserves n q f⟩

def cyclicQuotientDifference {B : Type*} [AddCommGroup B]
    (n : ℕ) (q : ZMod n →+ B) :
    ((ZMod n → ℤ) ⧸ periodicFunctions q) →+ ((ZMod n → ℤ) ⧸ periodicFunctions q) :=
  QuotientAddGroup.map (periodicFunctions q) (periodicFunctions q) (cyclicDifference n)
    (fun f hf => cyclicDifference_preserves n q f hf)

theorem cyclicQuotientDifference_injective {B : Type*} [AddCommGroup B]
    (n : ℕ) [NeZero n] (q : ZMod n →+ B) :
    Function.Injective (cyclicQuotientDifference n q) := by
  intro x y he
  obtain ⟨f,rfl⟩ := QuotientAddGroup.mk'_surjective (periodicFunctions q) x
  obtain ⟨g,rfl⟩ := QuotientAddGroup.mk'_surjective (periodicFunctions q) y
  change QuotientAddGroup.mk' (periodicFunctions q) (cyclicDifference n f)=
    QuotientAddGroup.mk' (periodicFunctions q) (cyclicDifference n g) at he
  have hc : cyclicDifference n (f-g) ∈ periodicFunctions q := by
    rw [← QuotientAddGroup.ker_mk' (periodicFunctions q)]
    change QuotientAddGroup.mk' (periodicFunctions q) (cyclicDifference n (f-g))=0
    rw [map_sub,map_sub,he,sub_self]
  have hg := cyclicDifference_detects n q (f-g) hc
  rw [← QuotientAddGroup.ker_mk' (periodicFunctions q)] at hg
  change QuotientAddGroup.mk' (periodicFunctions q) (f-g)=0 at hg
  rw [map_sub] at hg
  exact sub_eq_zero.mp hg

def cyclicAugmentation (n : ℕ) [NeZero n] : (ZMod n → ℤ) →+ ℤ where
  toFun f := ∑ x : ZMod n, f x
  map_zero' := by simp
  map_add' f g := by simp [Finset.sum_add_distrib]

theorem cyclicAugmentation_surjective (n : ℕ) [NeZero n] :
    Function.Surjective (cyclicAugmentation n) := by
  classical
  intro z
  refine ⟨fun x => if x=0 then z else 0,?_⟩
  simp [cyclicAugmentation]

theorem cyclicDifference_aug_zero (n : ℕ) [NeZero n] (f : ZMod n → ℤ) :
    cyclicAugmentation n (cyclicDifference n f)=0 := by
  classical
  change (∑ x : ZMod n, (f (x+1)-f x))=0
  rw [Finset.sum_sub_distrib]
  have h : (∑ x : ZMod n, f (x+1)) = ∑ x : ZMod n, f x := by
    exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod n)) _ _ (by intro x; rfl)
  rw [h,sub_self]

theorem cyclic_sum_range (n : ℕ) [NeZero n] (f : ZMod n → ℤ) :
    (∑ x : ZMod n, f x)=∑ i ∈ Finset.range n, f (i : ZMod n) := by
  classical
  apply Finset.sum_bij (fun (x : ZMod n) _ => x.val)
  · intro x _
    exact Finset.mem_range.mpr (ZMod.val_lt x)
  · intro x _ y _ h
    calc
      x = (x.val : ZMod n) := (ZMod.natCast_zmod_val x).symm
      _ = (y.val : ZMod n) := congrArg (fun r : ℕ => (r : ZMod n)) h
      _ = y := ZMod.natCast_zmod_val y
  · intro i hi
    exact ⟨(i : ZMod n),Finset.mem_univ _,ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)⟩
  · intro x _
    rw [ZMod.natCast_zmod_val]

theorem cyclicDifference_range (n : ℕ) [NeZero n] :
    (cyclicDifference n).range = (cyclicAugmentation n).ker := by
  ext f
  constructor
  · rintro ⟨g,rfl⟩
    exact cyclicDifference_aug_zero n g
  · intro hf
    let g : ZMod n → ℤ := fun x => ∑ i ∈ Finset.range x.val, f (i : ZMod n)
    have hsum : (∑ i ∈ Finset.range n, f (i : ZMod n))=0 := by
      rw [← cyclic_sum_range n f]
      exact hf
    refine ⟨g,?_⟩
    funext x
    change g (x+1)-g x=f x
    have hcast : x+1=((x.val+1 : ℕ) : ZMod n) := by
      rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]
    by_cases h : x.val+1<n
    · have hval : (x+1).val=x.val+1 := by rw [hcast,ZMod.val_natCast_of_lt h]
      simp only [g,hval,Finset.sum_range_succ,ZMod.natCast_zmod_val]
      omega
    · have hlast : x.val+1=n := by have := ZMod.val_lt x; omega
      have hzero : x+1=0 := by rw [hcast,hlast,ZMod.natCast_self]
      have hsum' := Finset.sum_range_succ (f := fun i : ℕ => f (i : ZMod n)) x.val
      rw [hlast,hsum,ZMod.natCast_zmod_val] at hsum'
      simp only [g,hzero,ZMod.val_zero,Finset.range_zero,Finset.sum_empty]
      omega

#print axioms cyclicDifference_detects
#print axioms cyclicQuotientDifference_injective
#print axioms cyclicDifference_range

end BurnsideRankTwo
