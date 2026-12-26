module

public import BurnsideRankTwo.AnalyticPresentation
public import BurnsideRankTwo.CosetLattice

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088

theorem exponent_one_group_card : Nat.card (H 2 1 2) = 1 := by
  have hall (x : H 2 1 2) : x = 1 := by
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.derivedSeries (B 2 1) 2) x
    have hy : y = 1 := by simpa using (nth y)
    rw [hy]
    exact map_one _
  letI : Subsingleton (H 2 1 2) := ⟨fun x y => (hall x).trans (hall y).symm⟩
  exact Nat.card_unique

theorem exponent_one_cycle_index :
    (analyticRelationLattice 1).relIndex (analyticCycleLattice 1) = 1 := by
  have h := order_eq_analytic_index 1
  simpa [exponent_one_group_card] using h.symm

theorem exponent_two_inv (x : B 2 2) : x⁻¹ = x := by
  have hs : x * x = 1 := by simpa [pow_two] using (nth x)
  exact (inv_eq_of_mul_eq_one_left hs)

theorem exponent_two_commutes (x y : B 2 2) : x * y = y * x := by
  calc
    x * y = (x*y)⁻¹ := (exponent_two_inv _).symm
    _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
    _ = y*x := by rw [exponent_two_inv, exponent_two_inv]

theorem exponent_two_commutator : commutator (B 2 2) = ⊥ := by
  apply le_antisymm _ bot_le
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  rw [Subgroup.mem_bot]
  exact commutatorElement_eq_one_iff_mul_comm.mpr (exponent_two_commutes x y)

theorem exponent_two_group_card : Nat.card (H 2 2 2) = 4 := by
  have h1 : Subgroup.derivedSeries (B 2 2) 1 = ⊥ := by
    change commutator (B 2 2) = ⊥
    exact exponent_two_commutator
  have h2 : Subgroup.derivedSeries (B 2 2) 2 = ⊥ := by
    rw [Subgroup.derivedSeries_succ, h1, Subgroup.commutator_bot_left]
  change Nat.card (B 2 2 ⧸ Subgroup.derivedSeries (B 2 2) 2) = 4
  rw [h2.trans h1.symm]
  exact Binary.card_A 2

theorem exponent_two_cycle_index :
    (analyticRelationLattice 2).relIndex (analyticCycleLattice 2) = 1 := by
  have h := order_eq_analytic_index 2
  rw [exponent_two_group_card] at h
  omega

#print axioms exponent_one_cycle_index
#print axioms exponent_two_cycle_index

end BurnsideRankTwo
