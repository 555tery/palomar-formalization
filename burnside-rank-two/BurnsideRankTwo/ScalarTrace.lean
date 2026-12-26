module

public import BurnsideRankTwo.IncidenceTrace
public import BurnsideRankTwo.RankTwoNormCorrection
public import BurnsideRankTwo.AverageTopMap

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators Classical

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem traceResidual_periodic (p k : ℕ) [Fact p.Prime] :
    InvariantUnder (deepestPlane p k) (traceResidual p k) := by
  intro a t ht
  have he : t ∈ (reducePlane p k).ker := (deepestPlane_eq_ker p k Fact.out) ▸ ht
  apply traceResidual_same_fiber p k
  rw [map_add, show reducePlane p k t = 0 from he, add_zero]

theorem rank_two_trace_identity (p k : ℕ) [Fact p.Prime] :
    (∑ i : Direction p k, subgroupIndicator (directionLine i)) =
      ((p^(k+1) : ℕ) : ℤ) • subgroupIndicator ⊥ + traceResidual p k := by
  classical
  funext v
  have he : (∑ i : Direction p k, subgroupIndicator (directionLine i)) v =
      lineMultiplicity p k v := by
    simp [lineMultiplicity, subgroupIndicator, Finset.sum_apply]
  rw [he]
  change lineMultiplicity p k v = ((p^(k+1) : ℕ) : ℤ) *
    subgroupIndicator (⊥ : AddSubgroup (ZMod (p^(k+1)) × ZMod (p^(k+1)))) v + traceResidual p k v
  by_cases hv : v = 0 <;> simp [traceResidual, subgroupIndicator, AddSubgroup.mem_bot, hv] <;> ring

theorem rank_two_weighted_correction_periodic (p k : ℕ) [Fact p.Prime]
    (K : AddSubgroup (ZMod (p^(k+1)) × ZMod (p^(k+1))))
    (hdiv : Nat.card K ∣ p^(k+1)) :
    InvariantUnder (deepestPlane p k) (normCorrection (p^(k+1)) directionLine K) := by
  classical
  exact rank_two_weighted_correction_of_trace p k Fact.out K hdiv (traceResidual p k)
    (traceResidual_periodic p k) (rank_two_trace_identity p k)

#print axioms rank_two_weighted_correction_periodic

theorem rank_two_projectedAverages_ker (p k : ℕ) [Fact p.Prime] :
    (projectedAverages (reducePlane p k) (directionLine (R := ZMod (p^(k+1))))).ker =
      periodicFunctions (reducePlane p k) := by
  classical
  have hc : InvariantUnder (reducePlane p k).ker (traceResidual p k) := by
    rw [← deepestPlane_eq_ker p k Fact.out]
    exact traceResidual_periodic p k
  exact projectedAverages_ker (reducePlane p k) directionLine
    ((p^(k+1) : ℕ) : ℤ)
    (by exact_mod_cast pow_ne_zero (k+1) (Fact.out : p.Prime).ne_zero)
    (traceResidual p k) hc (rank_two_trace_identity p k)

#print axioms rank_two_projectedAverages_ker

end BurnsideRankTwo
