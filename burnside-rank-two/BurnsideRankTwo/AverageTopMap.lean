module

public import BurnsideRankTwo.AverageDetection

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable {A B ι : Type*} [AddCommGroup A] [AddCommGroup B] [Finite A] [Fintype ι]

noncomputable def averageHom (H : AddSubgroup A) : (A → ℤ) →+ (A → ℤ) where
  toFun := subgroupAverage H
  map_zero' := by
    funext a
    simp [subgroupAverage]
  map_add' f g := by
    funext a
    simp [subgroupAverage,Finset.sum_add_distrib]

noncomputable def projectedAverages (q : A →+ B) (H : ι → AddSubgroup A) :
    (A → ℤ) →+ (ι → ((A → ℤ) ⧸ periodicFunctions q)) where
  toFun f i := QuotientAddGroup.mk' (periodicFunctions q) (averageHom (H i) f)
  map_zero' := by funext i; simp
  map_add' f g := by funext i; simp

theorem projectedAverages_ker (q : A →+ B) (H : ι → AddSubgroup A)
    (z : ℤ) (hz : z ≠ 0) (correction : A → ℤ)
    (hc : InvariantUnder q.ker correction)
    (htrace : (∑ i : ι, subgroupIndicator (H i)) =
      z • subgroupIndicator (⊥ : AddSubgroup A) + correction) :
    (projectedAverages q H).ker = periodicFunctions q := by
  ext f
  constructor
  · intro hf
    have hh : ∀ i, InvariantUnder q.ker (subgroupAverage (H i) f) := by
      intro i
      have h := congrFun (show projectedAverages q H f = 0 from hf) i
      change averageHom (H i) f ∈ (QuotientAddGroup.mk' (periodicFunctions q)).ker at h
      rw [QuotientAddGroup.ker_mk'] at h
      exact h
    exact averages_detect_periodicity H q.ker z hz correction hc htrace f hh
  · intro hf
    change projectedAverages q H f = 0
    funext i
    change QuotientAddGroup.mk' (periodicFunctions q) (averageHom (H i) f) = 0
    have h : averageHom (H i) f ∈ periodicFunctions q :=
      average_invariant_other (H i) q.ker f hf
    rw [← QuotientAddGroup.ker_mk' (periodicFunctions q)] at h
    exact h

open Classical in
theorem projected_single_direction (q : A →+ B) (H : ι → AddSubgroup A)
    (hcross : ∀ i j, i ≠ j → q.ker ≤ H i ⊔ H j)
    (i j : ι) (f : A → ℤ) (hf : InvariantUnder (H i) f) :
    projectedAverages q H f j =
      if j = i then Nat.card (H i) • QuotientAddGroup.mk' (periodicFunctions q) f else 0 := by
  classical
  by_cases h : j = i
  · subst j
    rw [if_pos rfl]
    change QuotientAddGroup.mk' (periodicFunctions q) (averageHom (H i) f) =
      Nat.card (H i) • QuotientAddGroup.mk' (periodicFunctions q) f
    rw [← map_nsmul]
    congr 1
    funext a
    change subgroupAverage (H i) f a = (Nat.card (H i) • f) a
    rw [average_fixed (H i) f hf]
    simp [Pi.smul_apply, nsmul_eq_mul]
  · rw [if_neg h]
    change QuotientAddGroup.mk' (periodicFunctions q) (averageHom (H j) f) = 0
    have hh : averageHom (H j) f ∈ periodicFunctions q := by
      intro a t ht
      exact average_invariant_sup (H j) (H i) f hf a t (hcross j i h ht)
    rw [← QuotientAddGroup.ker_mk' (periodicFunctions q)] at hh
    exact hh

end BurnsideRankTwo
