module

public import BurnsideRankTwo.RankTwoFullNormTransfer
public import BurnsideRankTwo.ScalarTrace

@[expose] public section

namespace BurnsideRankTwo

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem rank_two_full_norm_transfer_verified (p k : ℕ) [Fact p.Prime] :
    weightedNormLattice (p^(k+2)) (cyclicNormFamily (NormPlane p (k+2))) ⊓
      periodicFunctions (reducePlane p (k+1)) =
      (weightedNormLattice (p^k) (inflatedCyclicFamily p k Fact.out)).map
        (periodicPullback (reducePlane p (k+1))) := by
  classical
  apply rank_two_full_norm_transfer p k Fact.out
  intro v
  rw [← deepestPlane_eq_ker p (k+1) Fact.out]
  exact rank_two_weighted_correction_periodic p (k+1) _
    (cyclic_pair_divides_exponent _ _)

#print axioms rank_two_full_norm_transfer_verified

end BurnsideRankTwo
