module

public import BurnsideRankTwo.PrimePowerReduction
public import BurnsideRankTwo.NormCorrection

@[expose] public section

namespace BurnsideRankTwo

variable {R : Type*} [CommRing R]

def slopeEquiv (c : R) : slopeLine c ≃ R where
  toFun x := x.val.1
  invFun x := ⟨(x,c*x),(mem_slope _ _).2 rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl ((mem_slope _ _).1 x.property).symm)
  right_inv _ := rfl

def verticalEquiv (c : R) : verticalLine c ≃ R where
  toFun x := x.val.2
  invFun x := ⟨(c*x,x),(mem_vertical _ _).2 rfl⟩
  left_inv x := Subtype.ext (Prod.ext ((mem_vertical _ _).1 x.property).symm rfl)
  right_inv _ := rfl

theorem direction_card (x : R ⊕ {c : R // ¬ IsUnit c}) :
    Nat.card (directionLine x) = Nat.card R := by
  rcases x with a | a
  · exact Nat.card_congr (slopeEquiv a)
  · exact Nat.card_congr (verticalEquiv a.val)

theorem deepestPlane_le_direction_sup (p k : ℕ) (hp : p.Prime)
    (i : Direction p k) (K : AddSubgroup (ZMod (p^(k+1)) × ZMod (p^(k+1))))
    (hm : ¬ K ≤ directionLine i) :
    deepestPlane p k ≤ directionLine i ⊔ K := by
  classical
  change ¬ ∀ v, v ∈ K → v ∈ directionLine i at hm
  push_neg at hm
  obtain ⟨v,hv,hn⟩ := hm
  rcases i with c | c
  · apply deepestPlane_le_of_slope p k hp _ c v.1 v.2
    · exact (show slopeLine c ≤ slopeLine c ⊔ K from le_sup_left)
        ((mem_slope c _).2 (by simp))
    · exact (show K ≤ slopeLine c ⊔ K from le_sup_right) hv
    · intro he
      exact hn ((mem_slope c v).2 (by simpa [mul_comm] using sub_eq_zero.mp he))
  · apply deepestPlane_le_of_vertical p k hp _ c.val v.1 v.2
    · exact (show verticalLine c.val ≤ verticalLine c.val ⊔ K from le_sup_left)
        ((mem_vertical c.val _).2 (by simp))
    · exact (show K ≤ verticalLine c.val ⊔ K from le_sup_right) hv
    · intro he
      exact hn ((mem_vertical c.val v).2 (by simpa [mul_comm] using sub_eq_zero.mp he))

open scoped BigOperators

set_option maxHeartbeats 1000000 in
theorem rank_two_weighted_correction_of_trace (p k : ℕ) (hp : p.Prime)
    [NeZero (p^(k+1))] [Fintype (Direction p k)]
    (K : AddSubgroup (ZMod (p^(k+1)) × ZMod (p^(k+1))))
    (hdiv : Nat.card K ∣ p^(k+1))
    (correction : (ZMod (p^(k+1)) × ZMod (p^(k+1))) → ℤ)
    (hc : InvariantUnder (deepestPlane p k) correction)
    (htrace : (∑ i : Direction p k, subgroupIndicator (directionLine i)) =
      ((p^(k+1) : ℕ) : ℤ) • subgroupIndicator ⊥ + correction) :
    InvariantUnder (deepestPlane p k) (normCorrection (p^(k+1)) directionLine K) := by
  refine weighted_correction_periodic (p^(k+1)) directionLine K (deepestPlane p k)
    (pow_ne_zero _ hp.ne_zero) hdiv ?_ (deepestPlane_le_two_directions p k hp)
    (fun i => deepestPlane_le_direction_sup p k hp i K) correction hc htrace
  intro i
  rw [direction_card, Nat.card_eq_fintype_card, ZMod.card]

end BurnsideRankTwo
