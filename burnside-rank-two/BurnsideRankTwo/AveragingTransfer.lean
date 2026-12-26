module

public import Mathlib

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable {A : Type*} [AddCommGroup A] [Finite A]

def InvariantUnder (H : AddSubgroup A) (f : A → ℤ) : Prop :=
  ∀ a t : A, t ∈ H → f (a + t) = f a

noncomputable def subgroupAverage (H : AddSubgroup A) (f : A → ℤ) (a : A) : ℤ :=
  letI : Fintype H := Fintype.ofFinite H
  ∑ h : H, f (a + h.val)

theorem average_invariant_self (H : AddSubgroup A) (f : A → ℤ) :
    InvariantUnder H (subgroupAverage H f) := by
  classical
  letI : Fintype H := Fintype.ofFinite H
  intro a t ht
  unfold subgroupAverage
  refine Fintype.sum_equiv (Equiv.addLeft (⟨t, ht⟩ : H)) _ _ ?_
  intro h
  change f (a + t + h.val) = f (a + (t + h.val))
  rw [add_assoc]

theorem average_invariant_other (H K : AddSubgroup A) (f : A → ℤ)
    (hf : InvariantUnder K f) :
    InvariantUnder K (subgroupAverage H f) := by
  classical
  intro a t ht
  unfold subgroupAverage
  apply Finset.sum_congr rfl
  intro h _
  have he := hf (a + h.val) t ht
  simpa [add_assoc, add_left_comm, add_comm] using he

theorem average_invariant_sup (H K : AddSubgroup A) (f : A → ℤ)
    (hf : InvariantUnder K f) :
    InvariantUnder (H ⊔ K) (subgroupAverage H f) := by
  intro a t ht
  obtain ⟨u, hu, v, hv, rfl⟩ := AddSubgroup.mem_sup.mp ht
  rw [← add_assoc, average_invariant_other H K f hf _ v hv,
    average_invariant_self H f a u hu]

theorem average_fixed (H : AddSubgroup A) (f : A → ℤ)
    (hf : InvariantUnder H f) (a : A) :
    subgroupAverage H f a = (Nat.card H : ℤ) * f a := by
  classical
  letI : Fintype H := Fintype.ofFinite H
  unfold subgroupAverage
  calc
    (∑ h : H, f (a + h.val)) = ∑ _ : H, f a := by
      apply Finset.sum_congr rfl
      intro h _
      exact hf a h.val h.property
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul]

theorem invariant_of_average (H L : AddSubgroup A) (f : A → ℤ)
    (hf : InvariantUnder H f) (ha : InvariantUnder L (subgroupAverage H f)) :
    InvariantUnder L f := by
  intro a t ht
  have h := ha a t ht
  rw [average_fixed H f hf, average_fixed H f hf] at h
  have hn : (Nat.card H : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.card_pos : 0 < Nat.card H))
  exact mul_left_cancel₀ hn h

theorem average_sum {ι : Type*} [Fintype ι] (H : AddSubgroup A)
    (f : ι → A → ℤ) (a : A) :
    subgroupAverage H (∑ i : ι, f i) a = ∑ i : ι, subgroupAverage H (f i) a := by
  classical
  unfold subgroupAverage
  simp only [Finset.sum_apply]
  exact Finset.sum_comm

theorem separate_periodic_components {ι : Type*} [Fintype ι] (L : AddSubgroup A)
    (H : ι → AddSubgroup A) (f : ι → A → ℤ)
    (hf : ∀ i, InvariantUnder (H i) (f i))
    (hcross : ∀ i j, i ≠ j → L ≤ H i ⊔ H j)
    (hsum : InvariantUnder L (∑ i : ι, f i)) (i : ι) :
    InvariantUnder L (f i) := by
  classical
  apply invariant_of_average (H i) L (f i) (hf i)
  intro a t ht
  have h := average_invariant_other (H i) L (∑ j : ι, f j) hsum a t ht
  rw [average_sum, average_sum] at h
  have hrest :
      (∑ j ∈ Finset.univ.erase i, subgroupAverage (H i) (f j) (a+t)) =
        ∑ j ∈ Finset.univ.erase i, subgroupAverage (H i) (f j) a := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    exact average_invariant_sup (H i) (H j) (f j) (hf j) a t
      (hcross i j hji.symm ht)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i), hrest] at h
  exact add_left_cancel h

theorem invariant_sup_iff (H K : AddSubgroup A) (f : A → ℤ) :
    InvariantUnder (H ⊔ K) f ↔ InvariantUnder H f ∧ InvariantUnder K f := by
  constructor
  · intro h
    exact ⟨fun a t ht => h a t ((show H ≤ H ⊔ K from le_sup_left) ht), fun a t ht => h a t ((show K ≤ H ⊔ K from le_sup_right) ht)⟩
  · rintro ⟨hH, hK⟩ a t ht
    obtain ⟨u, hu, v, hv, rfl⟩ := AddSubgroup.mem_sup.mp ht
    rw [← add_assoc, hK _ _ hv, hH _ _ hu]

theorem sum_invariant {ι : Type*} [Fintype ι] (H : AddSubgroup A)
    (f : ι → A → ℤ) (hf : ∀ i, InvariantUnder H (f i)) :
    InvariantUnder H (∑ i : ι, f i) := by
  classical
  intro a t ht
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact hf i a t ht

theorem periodic_sum_intersection {ι : Type*} [Fintype ι] (L : AddSubgroup A)
    (H : ι → AddSubgroup A)
    (hcross : ∀ i j, i ≠ j → L ≤ H i ⊔ H j)
    (g : A → ℤ) :
    ((∃ f : ι → A → ℤ, (∀ i, InvariantUnder (H i) (f i)) ∧ g = ∑ i : ι, f i) ∧
        InvariantUnder L g) ↔
      ∃ f : ι → A → ℤ, (∀ i, InvariantUnder (H i ⊔ L) (f i)) ∧ g = ∑ i : ι, f i := by
  constructor
  · rintro ⟨⟨f, hf, rfl⟩, hsum⟩
    refine ⟨f, ?_, rfl⟩
    intro i
    exact (invariant_sup_iff (H i) L (f i)).2
      ⟨hf i, separate_periodic_components L H f hf hcross hsum i⟩
  · rintro ⟨f, hf, rfl⟩
    refine ⟨⟨f, fun i => ((invariant_sup_iff (H i) L (f i)).1 (hf i)).1, rfl⟩, ?_⟩
    exact sum_invariant L f fun i => ((invariant_sup_iff (H i) L (f i)).1 (hf i)).2

end BurnsideRankTwo
