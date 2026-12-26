module

public import BurnsideRankTwo.InflatedNormLattice
public import BurnsideRankTwo.ScalarTrace

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

theorem rank_two_full_norm_decomposition (p k : ℕ) (hp : p.Prime)
    [NeZero (p^(k+1))] [NeZero (p^(k+2))]
    [Fintype (Direction p k)] [Fintype (Direction p (k+1))]
    (hperiodic : ∀ v : NormPlane p (k+1), InvariantUnder (reducePlane p (k+1)).ker
      (normCorrection (p^(k+2)) directionLine
        (AddSubgroup.zmultiples (inflateNormPlane p (k+1) hp v)))) :
    weightedNormLattice (p^(k+2)) (cyclicNormFamily (NormPlane p (k+2))) =
      directionSum (directionLine (R := ZMod (p^(k+2)))) ⊔
      (weightedNormLattice (p^k) (inflatedCyclicFamily p k hp)).map
        (periodicPullback (reducePlane p (k+1))) := by
  apply exact_norm_lattice_decomposition
    (reducePlane p (k+1)) (reducePlane_surjective p (k+1))
    directionLine directionLine (p^(k+2)) (p^k) _ _
    (primitive_le_full_norms p (k+1) hp)
    (exact_primitive_periodic_intersection p (k+1) hp)
  · rintro K ⟨v,rfl⟩
    rcases cyclic_pair_primitive_or_inflated p (k+1) hp v with ⟨i,hi⟩ | ⟨w,hw⟩
    · left
      rw [hi]
      have he : weightedNorm (p^(k+2)) (directionLine i) = subgroupIndicator (directionLine i) := by
        unfold weightedNorm
        have hc : Nat.card (directionLine i) = p^(k+2) :=
          normDirection_card p (k+1) hp i
        rw [hc,Nat.div_self (pow_pos hp.pos _)]
        simp
      rw [he]
      exact single_direction_mem directionLine i _ (subgroupIndicator_invariant _)
    · right
      rw [hw]
      refine ⟨weightedNorm (p^k) (AddSubgroup.zmultiples
          (inflateNormPlane p k hp (reducePlane p k w))) -
          ∑ j : Direction p k, selectedPrimitive directionLine (AddSubgroup.zmultiples w) j,?_ ,
          rank_two_inflated_norm_correction_descends p k hp w (hperiodic w)⟩
      apply (weightedNormLattice (p^k) (inflatedCyclicFamily p k hp)).sub_mem
      · have hm := weightedNormLattice_gen (p^k) (inflatedCyclicFamily p k hp)
          (AddSubgroup.zmultiples (inflateNormPlane p k hp (reducePlane p k w)))
          ⟨reducePlane p k w,rfl⟩ 0
        simpa only [translateArray_zero] using hm
      · exact primitive_le_inflated_lower_norms p k hp
          (selectedPrimitive_sum_mem directionLine (AddSubgroup.zmultiples w))
  · rintro K' ⟨y,rfl⟩
    obtain ⟨w,hw⟩ := reducePlane_surjective p k y
    refine ⟨AddSubgroup.zmultiples (inflateNormPlane p (k+1) hp w),
      ⟨inflateNormPlane p (k+1) hp w,rfl⟩,
      ∑ j : Direction p k, selectedPrimitive directionLine (AddSubgroup.zmultiples w) j,
      selectedPrimitive_sum_mem (ι := Direction p k)
        (directionLine (R := ZMod (p^(k+1)))) (AddSubgroup.zmultiples w),?_⟩
    simpa only [hw] using rank_two_inflated_norm_correction_descends p k hp w (hperiodic w)

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem rank_two_norm_join_periodic (p k : ℕ) [Fact p.Prime] :
  weightedNormLattice (p^(k+2)) (cyclicNormFamily (NormPlane p (k+2))) ⊔
    periodicFunctions (reducePlane p (k+1)) =
  directionSum (directionLine (R := ZMod (p^(k+2)))) ⊔
    periodicFunctions (reducePlane p (k+1)) := by
  classical
  have h := rank_two_full_norm_decomposition p k (Fact.out : p.Prime) (by
    intro v
    rw [← deepestPlane_eq_ker p (k+1) Fact.out]
    exact rank_two_weighted_correction_periodic p (k+1) _
      (cyclic_pair_divides_exponent _ _))
  rw [h]
  have hl : (weightedNormLattice (p^k) (inflatedCyclicFamily p k Fact.out)).map
      (periodicPullback (reducePlane p (k+1))) ≤ periodicFunctions (reducePlane p (k+1)) := by
    intro f hf
    obtain ⟨g,_,rfl⟩ := hf
    rw [← pullback_range _ (reducePlane_surjective p (k+1))]
    exact ⟨g,rfl⟩
  apply le_antisymm
  · exact sup_le (sup_le le_sup_left (le_trans hl le_sup_right)) le_sup_right
  · exact sup_le (le_trans le_sup_left le_sup_left) le_sup_right


end BurnsideRankTwo
