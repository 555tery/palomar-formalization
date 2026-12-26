module

public import BurnsideRankTwo.RankTwoScalarIndex
public import BurnsideRankTwo.RankTwoScalarPeriodicIndex
public import BurnsideRankTwo.RankTwoScalarDecomposition
public import BurnsideRankTwo.PrimeNormBase
public import BurnsideRankTwo.PrimeIndex

@[expose] public section
namespace BurnsideRankTwo

noncomputable def scalarIndex (p k : ℕ) : ℕ :=
  (weightedNormLattice (p^k) (cyclicNormFamily (NormPlane p k))).index

theorem scalar_index_factor (p k : ℕ) [Fact p.Prime] :
  ∃ t : ℕ, scalarIndex p (k+2) = p^t * scalarIndex p k ^ (p^2) ∧
  2*t + (p+1)*(p^(k+1))^2 =
    (k+2)*((p^(k+1))^2*(p^2-1)) + 2*(p^(k+1))^2 := by
  obtain ⟨t,htop,ht⟩ := scalarTop_index p (k+1)
  refine ⟨t,?_,by simpa [Nat.add_assoc] using ht⟩
  unfold scalarIndex
  rw [split_index _ (periodicFunctions (reducePlane p (k+1)))]
  rw [rank_two_norm_join_periodic p k]
  rw [show (k+1)+1=k+2 by omega] at htop
  rw [htop, AddSubgroup.inf_relIndex_right, rank_two_scalar_periodic_relIndex]

theorem scalar_index_one (p : ℕ) [Fact p.Prime] :
  scalarIndex p 1 = p^(p*(p-1)/2) := by
  unfold scalarIndex
  have h := prime_full_norm_eq_directionSum p
  simp only [zero_add,pow_one] at h
  rw [h, ← primeLineLattice_eq_directionSum p, primeLineLattice_index]

#print axioms scalar_index_factor
#print axioms scalar_index_one
end BurnsideRankTwo
