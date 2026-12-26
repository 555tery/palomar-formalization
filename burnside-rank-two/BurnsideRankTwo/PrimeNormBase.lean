module

public import BurnsideRankTwo.InflatedNormLattice
public import BurnsideRankTwo.ScalarTrace

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

theorem prime_full_norm_eq_directionSum (p : ℕ) [Fact p.Prime] :
    weightedNormLattice (p^(0+1)) (cyclicNormFamily (NormPlane p (0+1))) =
      directionSum (directionLine (R := ZMod (p^(0+1)))) := by
  classical
  have hp : p.Prime := Fact.out
  letI : NeZero (p^(0+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  apply le_antisymm _ (primitive_le_full_norms p 0 hp)
  rw [weightedNormLattice,AddSubgroup.closure_le]
  rintro _ ⟨K,⟨v,rfl⟩,a,rfl⟩
  apply directionSum_translate
  rcases cyclic_pair_primitive_or_inflated p 0 hp v with ⟨i,hi⟩ | ⟨w,hw⟩
  · rw [hi]
    have hcard := normDirection_card p 0 hp i
    have hn : p^(0+1) ≠ 0 := pow_ne_zero _ hp.ne_zero
    have he : weightedNorm (p^(0+1)) (directionLine i) = subgroupIndicator (directionLine i) := by
      rw [weightedNorm,hcard,Nat.div_self (Nat.pos_of_ne_zero hn),Nat.cast_one,one_smul]
    rw [he,directionSum_eq_span]
    exact AddSubgroup.subset_closure ⟨i,subgroupIndicator_invariant _⟩
  · have hw0 : w = 0 := by
      change (w : ZMod 1 × ZMod 1) = 0
      exact @Subsingleton.elim (ZMod 1 × ZMod 1) inferInstance w 0
    have hv : v = 0 := by rw [hw,hw0,map_zero]
    have hz : AddSubgroup.zmultiples (0 : NormPlane p (0+1)) = ⊥ := by
      apply le_antisymm _ bot_le
      rw [AddSubgroup.zmultiples_le]
      exact AddSubgroup.zero_mem _
    rw [hv,hz]
    have hcard : Nat.card (⊥ : AddSubgroup (NormPlane p (0+1))) = 1 := by simp
    rw [weightedNorm,hcard,Nat.div_one]
    have hsum : (∑ i : Direction p 0, subgroupIndicator (directionLine i)) ∈
        directionSum (directionLine (R := ZMod (p^(0+1)))) := by
      have hh := selectedPrimitive_sum_mem (directionLine (R := ZMod (p^(0+1)))) ⊥
      simpa [selectedPrimitive] using hh
    have hc : traceResidual p 0 = 1 := by
      funext v
      exact traceResidual_base p v
    have hconst : (1 : NormPlane p (0+1) → ℤ) ∈ directionSum (directionLine (R := ZMod (p^(0+1)))) := by
      rw [directionSum_eq_span]
      exact AddSubgroup.subset_closure ⟨(Sum.inl 0 : Direction p 0),by intro x t ht; rfl⟩
    rw [rank_two_trace_identity,hc] at hsum
    have hmem := (directionSum (directionLine (R := ZMod (p^(0+1))))).sub_mem hsum hconst
    simpa using hmem

#print axioms prime_full_norm_eq_directionSum

end BurnsideRankTwo
