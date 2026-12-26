module

public import BurnsideRankTwo.SignedScalarSaturation
public import BurnsideRankTwo.PrimePeriodicGraph
public import BurnsideRankTwo.PrimeIndex

@[expose] public section

namespace BurnsideRankTwo

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem prime_signedScalarQ_index (p : ℕ) [Fact p.Prime] :
    ((directionSum (directionLine (R := ZMod (p^(0+1))))).map (signedScalarQProjection p 0)).relIndex
      (signedScalarQProjection p 0).range = p^(p*(p-1)/2) := by
  rw [signedScalarQ_directionSum_relIndex]
  have hp : periodicFunctions (reducePlane p 0) ≤
      directionSum (directionLine (R := ZMod (p^(0+1)))) := by
    intro f hf
    rw [prime_periodic_array_constant p f hf]
    apply AddSubgroup.zsmul_mem
    exact single_direction_mem directionLine (Sum.inl 0) 1 (by intro a t ht; rfl)
  rw [sup_eq_left.mpr hp]
  have hh : (directionSum (directionLine (R := ZMod p))).index = p^(p*(p-1)/2) := by
    rw [← primeLineLattice_eq_directionSum p]
    exact primeLineLattice_index p
  simpa only [Nat.zero_add,pow_one] using hh


#print axioms prime_signedScalarQ_index

end BurnsideRankTwo
