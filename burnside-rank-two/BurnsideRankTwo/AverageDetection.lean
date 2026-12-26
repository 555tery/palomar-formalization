module

public import BurnsideRankTwo.WeightedNorm

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable {A : Type*} [AddCommGroup A] [Finite A]

noncomputable def correlationSum (f g : A → ℤ) (a : A) : ℤ :=
  letI : Fintype A := Fintype.ofFinite A
  ∑ x : A, f (a+x) * g x

theorem correlation_invariant (L : AddSubgroup A) (f g : A → ℤ)
    (hg : InvariantUnder L g) :
    InvariantUnder L (correlationSum f g) := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  intro a t ht
  unfold correlationSum
  refine Fintype.sum_equiv (Equiv.addLeft t) _ _ ?_
  intro x
  have he := hg x t ht
  change f (a+t+x) * g x = f (a+(t+x)) * g (t+x)
  rw [add_assoc, add_comm t x, he]

theorem correlation_add (f g h : A → ℤ) (a : A) :
    correlationSum f (g+h) a = correlationSum f g a + correlationSum f h a := by
  classical
  unfold correlationSum
  simp [mul_add, Finset.sum_add_distrib]

theorem correlation_smul (f g : A → ℤ) (z : ℤ) (a : A) :
    correlationSum f (z • g) a = z * correlationSum f g a := by
  classical
  unfold correlationSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp [Pi.smul_apply, zsmul_eq_mul, mul_left_comm]

theorem correlation_sum {ι : Type*} [Fintype ι] (f : A → ℤ)
    (g : ι → A → ℤ) (a : A) :
    correlationSum f (∑ i : ι, g i) a = ∑ i : ι, correlationSum f (g i) a := by
  classical
  unfold correlationSum
  simp only [Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem correlation_indicator (H : AddSubgroup A) (f : A → ℤ) (a : A) :
    correlationSum f (subgroupIndicator H) a = subgroupAverage H f a := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  letI : Fintype H := Fintype.ofFinite H
  unfold correlationSum subgroupAverage
  simp only [subgroupIndicator, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun (x : H) _ => x.val) ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,x.property⟩
  · intro x _ y _ hxy
    exact Subtype.ext hxy
  · intro x hx
    exact ⟨⟨x,(Finset.mem_filter.1 hx).2⟩, Finset.mem_univ _, rfl⟩
  · intros
    rfl

theorem correlation_delta (f : A → ℤ) (a : A) :
    correlationSum f (subgroupIndicator (⊥ : AddSubgroup A)) a = f a := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  unfold correlationSum
  simp only [subgroupIndicator, AddSubgroup.mem_bot, mul_ite, mul_one, mul_zero]
  simp

theorem averages_detect_periodicity {ι : Type*} [Fintype ι]
    (H : ι → AddSubgroup A) (L : AddSubgroup A) (z : ℤ) (hz : z ≠ 0)
    (correction : A → ℤ) (hc : InvariantUnder L correction)
    (htrace : (∑ i : ι, subgroupIndicator (H i)) =
      z • subgroupIndicator (⊥ : AddSubgroup A) + correction)
    (f : A → ℤ) (hf : ∀ i, InvariantUnder L (subgroupAverage (H i) f)) :
    InvariantUnder L f := by
  classical
  have he (a : A) : (∑ i : ι, subgroupAverage (H i) f a) =
      z * f a + correlationSum f correction a := by
    calc
      _ = correlationSum f (∑ i : ι, subgroupIndicator (H i)) a := by
        rw [correlation_sum]
        exact Finset.sum_congr rfl fun i _ => (correlation_indicator (H i) f a).symm
      _ = _ := by rw [htrace, correlation_add, correlation_smul, correlation_delta]
  intro a t ht
  have hs : (∑ i : ι, subgroupAverage (H i) f (a+t)) =
      ∑ i : ι, subgroupAverage (H i) f a :=
    Finset.sum_congr rfl fun i _ => hf i a t ht
  rw [he, he, correlation_invariant L f correction hc a t ht] at hs
  exact mul_left_cancel₀ hz (add_right_cancel hs)

end BurnsideRankTwo
