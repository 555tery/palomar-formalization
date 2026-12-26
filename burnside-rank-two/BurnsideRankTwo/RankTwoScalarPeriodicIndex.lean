module

public import BurnsideRankTwo.RankTwoVerifiedNormTransfer
public import BurnsideRankTwo.RankTwoEmbeddedNormIndex

@[expose] public section

namespace BurnsideRankTwo

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem rank_two_scalar_periodic_relIndex (p k : ℕ) [Fact p.Prime] :
    (weightedNormLattice (p^(k+2)) (cyclicNormFamily (NormPlane p (k+2)))).relIndex
        (periodicFunctions (reducePlane p (k+1))) =
      (weightedNormLattice (p^k) (cyclicNormFamily (NormPlane p k))).index ^ (p^2) := by
  rw [← AddSubgroup.inf_relIndex_right]
  rw [rank_two_full_norm_transfer_verified p k]
  rw [pullback_index (reducePlane p (k+1)) (reducePlane_surjective p (k+1))]
  simpa only [inflatedCyclicFamily,cyclicNormFamily,pow_two] using
    rank_two_embedded_norm_index p k (Fact.out : p.Prime)

#print axioms rank_two_scalar_periodic_relIndex

end BurnsideRankTwo
