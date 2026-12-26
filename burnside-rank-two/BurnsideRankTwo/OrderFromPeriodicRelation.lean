module

public import BurnsideRankTwo.PeriodicFactorCast
public import BurnsideRankTwo.SignedPeriodicCycleImage
public import BurnsideRankTwo.BaseCases

@[expose] public section

namespace BurnsideRankTwo
open OMA.S_mo_485088 GridContraction ChainCoordinates

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

/-- Exact order conditional only on the relation-lattice part of log55 (3).
The periodic cycle intersection and all index factors are already proved. -/
theorem order_from_periodic_relation
    (p : ℕ) [Fact p.Prime]
    (hrelation : ∀ j : ℕ,
      analyticRelationLattice (p^(j+2)) ⊓ (signedPairGraphProjection p (j+1)).ker =
        ((fineInducedRelations p (p^j)).map
          (gridCycleCast (pow_succ' p j)).symm.toAddMonoidHom).map
            (signedPeriodicCyclePullback p j))
    (k : ℕ) :
    Finite (H 2 (p^k) 2) ∧ Nat.card (H 2 (p^k) 2) = p^closedExponent p k ∧
      2*(p-1)*closedExponent p k + (p^k-1)*(p^k+2*p) =
        (p-1)*(k*(p^k)^2+6*k) := by
  let C : ℕ → ℕ := fun j =>
    (analyticRelationLattice (p^j)).relIndex (analyticCycleLattice (p^j))
  have hC0 : C 0 = 1 := by
    change (analyticRelationLattice 1).relIndex (analyticCycleLattice 1) = 1
    exact exponent_one_cycle_index
  have hC1 : C 1 = p^((p-1)*(p-2)/2) := by
    simpa [C] using prime_actual_graph_index p
  have ha : 2*(p*(p-1)/2) = p*(p-1) := by
    have h := Nat.two_dvd_mul_sub_one p
    omega
  have hc : 2*((p-1)*(p-2)/2) = (p-1)*(p-2) := by
    have h := Nat.two_dvd_mul_sub_one (p-1)
    have he : p-2=p-1-1 := by omega
    rw [he]
    omega
  have hs : ∀ j : ℕ, ∃ t g : ℕ,
      scalarIndex p (j+2) = p^t * (scalarIndex p j)^(p^2) ∧
      C (j+2) = p^g * C j * (scalarIndex p j)^(p^2-1) ∧
      2*t + (p+1)*(p^(j+1))^2 =
        (j+2)*((p^(j+1))^2*(p^2-1)) + 2*(p^(j+1))^2 ∧
      g+(p+1)*p^(j+1)=t+2 := by
    intro j
    simpa only [C] using signed_scalar_graph_factors_of_cast_periodic p j
      (signedPeriodicCyclePullback_range p j) (hrelation j)
  apply order_from_index_factors p Fact.out (scalarIndex p) C
    (p*(p-1)/2) ((p-1)*(p-2)/2)
  · intro j _
    rfl
  · exact scalar_index_zero p
  · exact hC0
  · exact scalar_index_one p
  · exact hC1
  · exact ha
  · exact hc
  · exact hs

#print axioms order_from_periodic_relation
end BurnsideRankTwo
