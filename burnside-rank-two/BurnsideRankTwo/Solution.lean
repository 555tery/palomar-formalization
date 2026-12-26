module

public import BurnsideRankTwo.FinalWrapper
public import BurnsideRankTwo.OrderFromPowerLift
public import BurnsideRankTwo.AllPowerPeriodicLift
public import BurnsideRankTwo.PrimitivePowerLift
public import BurnsideRankTwo.GridFullNormLift

@[expose] public section

namespace BurnsideRankTwo
open OMA.S_mo_485088

local instance (p j : ℕ) [Fact p.Prime] : NeZero (p^j) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem order_prime_power (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    Finite (MetabelianBurnside (p ^ k)) ∧
    Nat.card (MetabelianBurnside (p ^ k)) = p ^ orderExponent p k ∧
    2 * (p - 1) * orderExponent p k + (p ^ k - 1) * (p ^ k + 2 * p) =
      (p - 1) * (k * (p ^ k) ^ 2 + 6 * k) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have hpower : ∀ j (t : Binary.A (p^(j+1))) (w : Words 2),
      gridEdgePullback (reducePlane p (j+1))
        (binaryEdgeArray (p^(j+1))
          ((trace (Binary.P (p^(j+1))) (w^(p^(j+1)))).cost t)) ∈
      (analyticRelationLattice (p^(j+2))).map
        (binaryEdgeArray (p^(j+2))).toAddMonoidHom := by
    intro j t w
    letI : Finite (Binary.A (p^(j+2))) :=
      Finite.of_equiv _ (Binary.grid (p^(j+2))).symm
    letI : Fintype (Binary.A (p^(j+2))) := Fintype.ofFinite _
    exact all_power_pullback_of_primitive_and_norm p j
      (fun b u hu => primitive_power_pullback p j u b hu)
      (fun b g c hc => full_grid_norm_cycle_lift p j b g c hc) t w
  exact order_from_periodic_power_lift p hpower k

#print axioms order_prime_power
end BurnsideRankTwo
