module

public import BurnsideRankTwo.AverageDetection

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable {A : Type*} [AddCommGroup A] [Finite A]

theorem weightedNorm_invariant (n : ℕ) (K : AddSubgroup A) :
    InvariantUnder K (weightedNorm n K) := by
  intro a t ht
  simp only [weightedNorm, Pi.smul_apply]
  rw [subgroupIndicator_invariant K a t ht]

theorem average_sub (H : AddSubgroup A) (f g : A → ℤ) (a : A) :
    subgroupAverage H (f-g) a = subgroupAverage H f a - subgroupAverage H g a := by
  classical
  unfold subgroupAverage
  simp [Finset.sum_sub_distrib]

noncomputable def selectedPrimitive {ι : Type*} (H : ι → AddSubgroup A)
    (K : AddSubgroup A) (i : ι) : A → ℤ := by
  classical
  exact if K ≤ H i then subgroupIndicator (H i) else 0

theorem selectedPrimitive_invariant {ι : Type*} (H : ι → AddSubgroup A)
    (K : AddSubgroup A) (i : ι) :
    InvariantUnder (H i) (selectedPrimitive H K i) := by
  classical
  by_cases hk : K ≤ H i
  · simpa [selectedPrimitive, hk] using subgroupIndicator_invariant (H i)
  · simp only [selectedPrimitive, hk, if_false]
    intro a t ht
    rfl

noncomputable def normCorrection {ι : Type*} [Fintype ι]
    (n : ℕ) (H : ι → AddSubgroup A) (K : AddSubgroup A) : A → ℤ :=
  weightedNorm n K - ∑ i : ι, selectedPrimitive H K i

theorem correction_average_periodic {ι : Type*} [Fintype ι]
    (n : ℕ) (H : ι → AddSubgroup A) (K L : AddSubgroup A)
    (hdiv : Nat.card K ∣ n)
    (hcard : ∀ i, Nat.card (H i) = n)
    (hcross : ∀ i j, i ≠ j → L ≤ H i ⊔ H j)
    (hmiss : ∀ i, ¬ K ≤ H i → L ≤ H i ⊔ K)
    (i : ι) :
    InvariantUnder L (subgroupAverage (H i) (normCorrection n H K)) := by
  classical
  have rest (a : A) (t : A) (ht : t ∈ L) :
      (∑ j ∈ Finset.univ.erase i, subgroupAverage (H i) (selectedPrimitive H K j) (a+t)) =
        ∑ j ∈ Finset.univ.erase i, subgroupAverage (H i) (selectedPrimitive H K j) a := by
    apply Finset.sum_congr rfl
    intro j hj
    exact average_invariant_sup (H i) (H j) _ (selectedPrimitive_invariant H K j)
      a t (hcross i j (Finset.mem_erase.1 hj).1.symm ht)
  have own (a : A) :
      subgroupAverage (H i) (weightedNorm n K) a -
        subgroupAverage (H i) (selectedPrimitive H K i) a =
        if K ≤ H i then 0 else subgroupAverage (H i) (weightedNorm n K) a := by
    by_cases h : K ≤ H i
    · rw [if_pos h, selectedPrimitive, if_pos h, weightedNorm_average,
        inf_eq_left.mpr h, sup_eq_right.mpr h,
        ← Nat.cast_mul, Nat.div_mul_cancel hdiv]
      rw [average_fixed _ _ (subgroupIndicator_invariant _), hcard]
      exact sub_self _
    · simp [selectedPrimitive, h, subgroupAverage]
  have own_invariant (a t : A) (ht : t ∈ L) :
      (if K ≤ H i then 0 else subgroupAverage (H i) (weightedNorm n K) (a+t)) =
        if K ≤ H i then 0 else subgroupAverage (H i) (weightedNorm n K) a := by
    by_cases h : K ≤ H i
    · simp [h]
    · simp only [h, if_false]
      exact average_invariant_sup (H i) K _ (weightedNorm_invariant n K) a t (hmiss i h ht)
  intro a t ht
  unfold normCorrection
  rw [average_sub, average_sub, average_sum, average_sum]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i), rest a t ht]
  rw [sub_add_eq_sub_sub_swap, sub_add_eq_sub_sub_swap, own, own, own_invariant a t ht]

theorem weighted_correction_periodic {ι : Type*} [Fintype ι]
    (n : ℕ) (H : ι → AddSubgroup A) (K L : AddSubgroup A)
    (hn : n ≠ 0) (hdiv : Nat.card K ∣ n)
    (hcard : ∀ i, Nat.card (H i) = n)
    (hcross : ∀ i j, i ≠ j → L ≤ H i ⊔ H j)
    (hmiss : ∀ i, ¬ K ≤ H i → L ≤ H i ⊔ K)
    (correction : A → ℤ) (hc : InvariantUnder L correction)
    (htrace : (∑ i : ι, subgroupIndicator (H i)) =
      (n : ℤ) • subgroupIndicator (⊥ : AddSubgroup A) + correction) :
    InvariantUnder L (normCorrection n H K) := by
  apply averages_detect_periodicity H L (n : ℤ) (by exact_mod_cast hn) correction hc htrace
  exact correction_average_periodic n H K L hdiv hcard hcross hmiss

end BurnsideRankTwo
