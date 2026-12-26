module

public import BurnsideRankTwo.CoefficientArrayNorm

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable {Q A : Type*} [Group Q] [AddCommGroup A] [Finite A]

theorem cyclic_coefficient_along (h : Q →* Multiplicative A)
    (n : ℕ) (t g : Q) (f : A → ℤ) :
    CoefficientNorm.cyclicNorm (fun a => coefficientShift (h a)) n t g f =
      CoefficientNorm.cyclicNorm coefficientShift n (h t) (h g) f := by
  rw [CoefficientNorm.cyclicNorm_apply,CoefficientNorm.cyclicNorm_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,map_pow]

theorem coefficient_normLattice_along_eq_weighted (h : Q →* Multiplicative A)
    (n : ℕ) (hexp : ∀ g : Q, n • (h g).toAdd=0) :
    CoefficientNorm.normLattice (fun t => coefficientShift (h t)) n =
      weightedNormLattice n (Set.range (fun g : Q => AddSubgroup.zmultiples (h g).toAdd)) := by
  classical
  letI : Fintype A := Fintype.ofFinite _
  apply le_antisymm
  · rw [CoefficientNorm.normLattice,AddSubgroup.closure_le]
    rintro _ ⟨t,g,f,rfl⟩
    rw [cyclic_coefficient_along h,coefficient_array_expand f,map_sum]
    apply AddSubgroup.sum_mem
    intro a _
    rw [map_zsmul,cyclic_coefficient_delta n (h t) (h g) a (hexp g)]
    exact (weightedNormLattice n _).zsmul_mem
      (weightedNormLattice_gen n (Set.range (fun u : Q => AddSubgroup.zmultiples (h u).toAdd))
        _ ⟨g,rfl⟩ _) _
  · rw [weightedNormLattice,AddSubgroup.closure_le]
    rintro _ ⟨_,⟨g,rfl⟩,a,rfl⟩
    have hc := cyclic_coefficient_delta n (h 1) (h g) (-a) (hexp g)
    rw [← cyclic_coefficient_along h] at hc
    have ht : (h 1).toAdd - -a=a := by
      rw [map_one]
      change (0 : A) - -a=a
      simp
    rw [ht] at hc
    rw [← hc]
    exact AddSubgroup.subset_closure ⟨1,g,coefficientDelta (-a),rfl⟩

#print axioms coefficient_normLattice_along_eq_weighted

end BurnsideRankTwo
