module

public import BurnsideRankTwo.PeriodicLiftNorm
public import BurnsideRankTwo.RankTwoVerifiedNormTransfer

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088
open scoped BigOperators

theorem gridCurl_coefficientShift (n : ℕ) [NeZero n]
    (t : Multiplicative (ZMod n × ZMod n)) (f : (ZMod n × ZMod n) → ℤ) :
    gridCurl n (coefficientShift t f) = shiftArrayPair t.toAdd (gridCurl n f) := by
  apply Prod.ext
  · funext x
    change f (x+(0,1)+t.toAdd)-f (x+t.toAdd) =
      f (x+t.toAdd+(0,1))-f (x+t.toAdd)
    rw [show x+(0,1)+t.toAdd = x+t.toAdd+(0,1) by abel]
  · funext x
    change -(f (x+(1,0)+t.toAdd)-f (x+t.toAdd)) =
      -(f (x+t.toAdd+(1,0))-f (x+t.toAdd))
    rw [show x+(1,0)+t.toAdd = x+t.toAdd+(1,0) by abel]

theorem gridCurl_mem_relation_of_scalar_norm (n : ℕ) [NeZero n]
    (f : (ZMod n × ZMod n) → ℤ)
    (hf : f ∈ weightedNormLattice n (cyclicNormFamily (ZMod n × ZMod n))) :
    gridCurl n f ∈ gridRelationLattice n := by
  have hexp (g : ZMod n × ZMod n) : n • g = 0 := by
    apply Prod.ext <;> simp [nsmul_eq_mul]
  have heq := coefficient_normLattice_eq_weighted n hexp
  change f ∈ weightedNormLattice n (Set.range fun g : ZMod n × ZMod n =>
    AddSubgroup.zmultiples g) at hf
  rw [← heq] at hf
  have hle : CoefficientNorm.normLattice (coefficientShift (A := ZMod n × ZMod n)) n ≤
      (gridRelationLattice n).comap (gridCurl n) := by
    rw [CoefficientNorm.normLattice,AddSubgroup.closure_le]
    rintro _ ⟨t,g,z,rfl⟩
    obtain ⟨T,hT⟩ := (Binary.grid n).surjective t.toAdd
    obtain ⟨G,hG⟩ := (Binary.grid n).surjective g.toAdd
    change Binary.xy T = t.toAdd at hT
    change Binary.xy G = g.toAdd at hG
    change gridCurl n (CoefficientNorm.cyclicNorm coefficientShift n t g z) ∈
      gridRelationLattice n
    rw [CoefficientNorm.cyclicNorm_apply,map_sum]
    simp_rw [gridCurl_coefficientShift]
    have h := grid_norm_cycle_relation n T G (gridCurl n z) (gridCurl_boundary_zero n z)
    rw [hT,hG] at h
    exact h
  exact hle hf

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem gridCurl_pullback_mem_relation_of_inflated_norm (p k : ℕ) [Fact p.Prime]
    (f : NormPlane p (k+1) → ℤ)
    (hf : f ∈ weightedNormLattice (p^k) (inflatedCyclicFamily p k Fact.out)) :
    gridEdgePullback (reducePlane p (k+1)) (gridCurl (p^(k+1)) f) ∈
      gridRelationLattice (p^(k+2)) := by
  rw [gridCurl_pullback (p^(k+2)) (p^(k+1)) (reducePlane p (k+1))
    (by simp [reducePlane]) (by simp [reducePlane])]
  apply gridCurl_mem_relation_of_scalar_norm
  have hmem : periodicPullback (reducePlane p (k+1)) f ∈
      (weightedNormLattice (p^k) (inflatedCyclicFamily p k Fact.out)).map
        (periodicPullback (reducePlane p (k+1))) := ⟨f,hf,rfl⟩
  rw [← rank_two_full_norm_transfer_verified p k] at hmem
  exact hmem.1

#print axioms gridCurl_mem_relation_of_scalar_norm
#print axioms gridCurl_pullback_mem_relation_of_inflated_norm

end BurnsideRankTwo
