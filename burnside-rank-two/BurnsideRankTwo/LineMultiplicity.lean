module

public import BurnsideRankTwo.ReductionFibers
public import BurnsideRankTwo.UnitDirections

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

noncomputable def lineMultiplicity (p k : ℕ) [NeZero (p^(k+1))]
    (v : ZMod (p^(k+1)) × ZMod (p^(k+1))) : ℤ := by
  classical
  exact ∑ i : Direction p k, if v ∈ directionLine i then 1 else 0

theorem lineMultiplicity_zero (p k : ℕ) (hp : p.Prime) [NeZero (p^(k+1))] :
    lineMultiplicity p k 0 = ((p+1)*p^k : ℕ) := by
  classical
  unfold lineMultiplicity
  simp only [AddSubgroup.zero_mem, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [← Nat.card_eq_fintype_card, normalized_direction_count p k hp]

theorem lineMultiplicity_unit (p k : ℕ) [NeZero (p^(k+1))]
    (v : ZMod (p^(k+1)) × ZMod (p^(k+1)))
    (hu : IsUnit v.1 ∨ IsUnit v.2) : lineMultiplicity p k v = 1 := by
  classical
  obtain ⟨i, hi, hui⟩ := unique_direction_of_unit v.1 v.2 hu
  unfold lineMultiplicity
  rw [Finset.sum_eq_single i]
  · exact if_pos hi
  · intro j _ hj
    exact if_neg fun h => hj (hui j h)
  · simp

theorem lineMultiplicity_inflate (p k : ℕ) (hp : p.Prime)
    [NeZero (p^(k+1))] [NeZero (p^(k+2))]
    (x y : ZMod (p^(k+1))) :
    lineMultiplicity p (k+1) (inflate p (k+1) x, inflate p (k+1) y) =
      (p : ℤ) * lineMultiplicity p k (x,y) := by
  classical
  have hs := sum_uniform_fibers (reduceRing p (k+1)) p
    (reduction_fiber_card p (k+1) hp)
    (fun c => if (x,y) ∈ slopeLine c then (1 : ℤ) else 0)
  have hv := sum_uniform_fibers (reduceNonunit p k hp) p
    (reduction_nonunit_fiber_card p k hp)
    (fun c => if (x,y) ∈ verticalLine c.val then (1 : ℤ) else 0)
  simp only [lineMultiplicity, Fintype.sum_sum_type, directionLine,
    inflate_slope_iff p (k+1) hp, inflate_vertical_iff p (k+1) hp]
  change ((∑ c : ZMod (p^(k+2)), if (x,y) ∈ slopeLine (reduceRing p (k+1) c) then (1 : ℤ) else 0) +
    ∑ c : {a : ZMod (p^(k+2)) // ¬ IsUnit a},
      if (x,y) ∈ verticalLine (reduceNonunit p k hp c).val then (1 : ℤ) else 0) = _
  rw [hs,hv,mul_add]
  congr 2

theorem inflate_reduce (p k : ℕ) (hp : p.Prime) (x : ZMod (p^(k+1))) :
    reduceRing p (k+1) (inflate p (k+1) x) =
      inflate p k (reduceRing p k x) := by
  letI : NeZero (p^(k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨a,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [inflate_natCast, reduceRing_natCast, reduceRing_natCast, inflate_natCast]

end BurnsideRankTwo
