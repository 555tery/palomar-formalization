module

public import BurnsideRankTwo.CosetLattice

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable {A : Type*} [AddCommGroup A] [Finite A]

noncomputable def subgroupIndicator (K : AddSubgroup A) (a : A) : ℤ := by
  classical
  exact if a ∈ K then 1 else 0

theorem subgroupIndicator_invariant (K : AddSubgroup A) :
    InvariantUnder K (subgroupIndicator K) := by
  classical
  intro a t ht
  have he : a+t ∈ K ↔ a ∈ K := by
    constructor
    · intro h
      simpa using K.sub_mem h ht
    · intro h
      exact K.add_mem h ht
  simp [subgroupIndicator, he]

theorem indicator_average_at_zero (K L : AddSubgroup A) :
    subgroupAverage L (subgroupIndicator K) 0 = (Nat.card (K ⊓ L : AddSubgroup A) : ℤ) := by
  classical
  letI : Fintype L := Fintype.ofFinite L
  letI : Fintype (K ⊓ L : AddSubgroup A) := Fintype.ofFinite _
  let S : Finset L := Finset.univ.filter fun t => t.val ∈ K
  let e : (K ⊓ L : AddSubgroup A) ≃ S :=
    { toFun := fun x => ⟨⟨x.val,x.property.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,x.property.1⟩⟩
      invFun := fun x => ⟨x.val.val, (Finset.mem_filter.1 x.property).2,x.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc : S.card = Nat.card (K ⊓ L : AddSubgroup A) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_coe]
  unfold subgroupAverage
  simp only [zero_add, subgroupIndicator]
  rw [← hc]
  simp [S, Finset.sum_ite]

theorem indicator_average (K L : AddSubgroup A) (a : A) :
    subgroupAverage L (subgroupIndicator K) a =
      (Nat.card (K ⊓ L : AddSubgroup A) : ℤ) * subgroupIndicator (K ⊔ L) a := by
  classical
  by_cases ha : a ∈ K ⊔ L
  · obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp ha
    have h1 := average_invariant_self L (subgroupIndicator K) x y hy
    have h2 := average_invariant_other L K (subgroupIndicator K)
      (subgroupIndicator_invariant K) 0 x hx
    rw [zero_add] at h2
    rw [h1,h2,indicator_average_at_zero]
    simp [subgroupIndicator, AddSubgroup.mem_sup.2 ⟨x,hx,y,hy,rfl⟩]
  · have hh : ∀ t : L, a + t.val ∉ K := by
      intro t ht
      apply ha
      exact AddSubgroup.mem_sup.2 ⟨a+t.val,ht,-t.val,L.neg_mem t.property,by abel⟩
    simp [subgroupAverage, subgroupIndicator, hh, ha]

noncomputable def weightedNorm (n : ℕ) (K : AddSubgroup A) : A → ℤ :=
  ((n / Nat.card K : ℕ) : ℤ) • subgroupIndicator K

theorem weightedNorm_average (n : ℕ) (K L : AddSubgroup A) (a : A) :
    subgroupAverage L (weightedNorm n K) a =
      ((n / Nat.card K : ℕ) : ℤ) * (Nat.card (K ⊓ L : AddSubgroup A) : ℤ) * subgroupIndicator (K ⊔ L) a := by
  classical
  have hc : subgroupAverage L (weightedNorm n K) a =
      ((n / Nat.card K : ℕ) : ℤ) * subgroupAverage L (subgroupIndicator K) a := by
    unfold subgroupAverage weightedNorm
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    simp [Pi.smul_apply, zsmul_eq_mul]
  simp [hc, indicator_average, mul_assoc]

end BurnsideRankTwo
