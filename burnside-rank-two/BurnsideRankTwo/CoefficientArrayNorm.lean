module

public import BurnsideRankTwo.CoefficientNorm
public import BurnsideRankTwo.WeightedNormLattice

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

theorem sum_range_periodic_mul (d : ℕ) (f : ℕ → ℤ)
    (hf : ∀ j, f (d+j) = f j) (q : ℕ) :
    (∑ j ∈ Finset.range (d*q), f j) = q • (∑ j ∈ Finset.range d, f j) := by
  have hs (k j : ℕ) : f (d*k+j) = f j := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he : d*(k+1)+j = d + (d*k+j) := by rw [Nat.mul_succ]; omega
      rw [he,hf,ih]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,ih]
    simp_rw [hs]
    rw [succ_nsmul]

variable {A : Type*} [AddCommGroup A] [Finite A]

noncomputable def coefficientDelta (a x : A) : ℤ := by
  classical
  exact if x=a then 1 else 0

def coefficientShift (a : Multiplicative A) : (A → ℤ) →+ (A → ℤ) where
  toFun f x := f (x+a.toAdd)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem zmultiples_card_order (g : A) :
    Nat.card (AddSubgroup.zmultiples g) = addOrderOf g :=
  (Nat.card_congr (finEquivZMultiples (isOfFinAddOrder_of_finite g))).symm.trans (Nat.card_fin _)

theorem one_period_delta_count (g a w : A) :
    (∑ j ∈ Finset.range (addOrderOf g), coefficientDelta a (w+j • g)) =
      subgroupIndicator (AddSubgroup.zmultiples g) (w-a) := by
  classical
  let K := AddSubgroup.zmultiples g
  letI : Fintype K := Fintype.ofFinite _
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ b : K, coefficientDelta a (w+b.val) := by
      exact Fintype.sum_equiv (finEquivZMultiples (isOfFinAddOrder_of_finite g)) _ _ (fun j => rfl)
    _ = _ := by
      have hiff : a-w ∈ K ↔ w-a ∈ K := by
        constructor
        · intro h
          have hh := K.neg_mem h
          convert hh using 1 <;> abel
        · intro h
          have hh := K.neg_mem h
          convert hh using 1 <;> abel
      by_cases hk : a-w ∈ K
      · let b : K := ⟨a-w,hk⟩
        rw [Finset.sum_eq_single b]
        · have hb : w+b.val=a := by dsimp [b]; abel
          have hw := hiff.mp hk
          simpa [coefficientDelta,subgroupIndicator,hb,hw,K]
        · intro u _ hne
          unfold coefficientDelta
          apply if_neg
          intro h
          apply hne
          apply Subtype.ext
          change u.val = a-w
          exact eq_sub_iff_add_eq.mpr (by simpa [add_comm] using h)
        · simp
      · have hw : w-a ∉ K := fun h => hk (hiff.mpr h)
        simp only [subgroupIndicator,show w-a ∉ AddSubgroup.zmultiples g from hw,if_false]
        apply Finset.sum_eq_zero
        intro u _
        unfold coefficientDelta
        apply if_neg
        intro h
        have h' : u.val = a-w := eq_sub_iff_add_eq.mpr (by simpa [add_comm] using h)
        exact hk (h' ▸ u.property)

theorem cyclic_coefficient_delta (n : ℕ) (t g : Multiplicative A)
    (a : A) (hn : n • g.toAdd = 0) :
    CoefficientNorm.cyclicNorm coefficientShift n t g (coefficientDelta a) =
      translateArray (t.toAdd-a) (weightedNorm n (AddSubgroup.zmultiples g.toAdd)) := by
  classical
  let d := addOrderOf g.toAdd
  have hdvd : d ∣ n := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn
  have hd : d*(n/d)=n := Nat.mul_div_cancel' hdvd
  funext v
  rw [CoefficientNorm.cyclicNorm_apply,Finset.sum_apply]
  change (∑ j ∈ Finset.range n, coefficientDelta a (v+(t*g^j).toAdd)) = _
  have he (j : ℕ) : (t*g^j).toAdd = t.toAdd+j • g.toAdd := rfl
  simp_rw [he,← add_assoc]
  have hperiod (j : ℕ) :
      coefficientDelta a (v+t.toAdd+(d+j) • g.toAdd) =
        coefficientDelta a (v+t.toAdd+j • g.toAdd) := by
    rw [add_nsmul]
    change coefficientDelta a (v+t.toAdd+(addOrderOf g.toAdd • g.toAdd+j • g.toAdd))=_
    rw [addOrderOf_nsmul_eq_zero,zero_add]
  have hsum : (∑ j ∈ Finset.range n, coefficientDelta a (v+t.toAdd+j • g.toAdd)) = (n/d) • (∑ j ∈ Finset.range d, coefficientDelta a (v+t.toAdd+j • g.toAdd)) := by
    nth_rw 1 [← hd]
    exact sum_range_periodic_mul d (fun j => coefficientDelta a (v+t.toAdd+j • g.toAdd)) hperiod (n/d)
  rw [hsum]
  change (n/d) • (∑ j ∈ Finset.range (addOrderOf g.toAdd),
    coefficientDelta a (v+t.toAdd+j • g.toAdd)) = _
  rw [one_period_delta_count]
  simp only [translateArray,weightedNorm,zmultiples_card_order,Pi.smul_apply]
  change (n/d) • subgroupIndicator (AddSubgroup.zmultiples g.toAdd) (v+t.toAdd-a) =
    ((n/d : ℕ) : ℤ) • subgroupIndicator (AddSubgroup.zmultiples g.toAdd) (v+(t.toAdd-a))
  rw [← add_sub_assoc,nsmul_eq_mul,zsmul_eq_mul]
  simp

theorem coefficient_array_expand [Fintype A] (f : A → ℤ) :
    f = ∑ a : A, f a • coefficientDelta a := by
  classical
  funext v
  rw [Finset.sum_apply,Finset.sum_eq_single v]
  · simp [coefficientDelta]
  · intro a _ ha; simp [coefficientDelta,Ne.symm ha]
  · simp

theorem coefficient_normLattice_eq_weighted (n : ℕ)
    (hexp : ∀ g : A, n • g = 0) :
    CoefficientNorm.normLattice (coefficientShift (A:=A)) n =
      weightedNormLattice n (Set.range (fun g : A => AddSubgroup.zmultiples g)) := by
  classical
  letI : Fintype A := Fintype.ofFinite _
  apply le_antisymm
  · rw [CoefficientNorm.normLattice,AddSubgroup.closure_le]
    rintro _ ⟨t,g,f,rfl⟩
    rw [coefficient_array_expand f,map_sum]
    apply AddSubgroup.sum_mem
    intro a _
    rw [map_zsmul,cyclic_coefficient_delta n t g a (hexp g.toAdd)]
    exact (weightedNormLattice n _).zsmul_mem
      (weightedNormLattice_gen n (Set.range (fun u : A => AddSubgroup.zmultiples u)) _ ⟨g.toAdd,rfl⟩ _) _
  · rw [weightedNormLattice,AddSubgroup.closure_le]
    rintro _ ⟨_,⟨g,rfl⟩,a,rfl⟩
    have hc := cyclic_coefficient_delta n (Multiplicative.ofAdd a) (Multiplicative.ofAdd g) 0 (hexp g)
    change CoefficientNorm.cyclicNorm coefficientShift n (Multiplicative.ofAdd a)
      (Multiplicative.ofAdd g) (coefficientDelta 0) =
      translateArray (a-0) (weightedNorm n (AddSubgroup.zmultiples g)) at hc
    rw [sub_zero] at hc
    rw [← hc]
    exact AddSubgroup.subset_closure ⟨_,_,_,rfl⟩

#print axioms coefficient_normLattice_eq_weighted

end BurnsideRankTwo
