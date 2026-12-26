module

public import BurnsideRankTwo.RankTwoScalarIndex
public import BurnsideRankTwo.IndexRecurrenceFactors

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem scalarTop_index_primitiveLength (p k : ℕ) [Fact p.Prime] :
    ∃ t : ℕ,
      ((directionSum (directionLine (R := ZMod (p^((k+1)+1))))) ⊔
        periodicFunctions (reducePlane p (k+1))).index = p^t ∧
      (t : ℚ) = primitiveLength p ((k+2 : ℕ) : ℚ) ((p : ℚ)^(k+1)) := by
  obtain ⟨t, ht, hex⟩ := scalarTop_index p (k+1)
  refine ⟨t, ht, ?_⟩
  apply top_exponent_matches_primitiveLength p k t Fact.out
  simpa only [Nat.add_assoc] using hex

#print axioms scalarTop_index_primitiveLength

end BurnsideRankTwo
