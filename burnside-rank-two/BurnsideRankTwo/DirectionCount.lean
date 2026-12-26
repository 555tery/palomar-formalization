module

public import Mathlib

@[expose] public section

namespace BurnsideRankTwo

def nonunitEquiv (p k : ℕ) (hp : p.Prime) :
    Fin (p ^ k) ≃ {x : ZMod (p ^ (k + 1)) // ¬ IsUnit x} := by
  letI : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine
    { toFun := fun i => ⟨((p * i.val : ℕ) : ZMod (p ^ (k + 1))), ?_⟩
      invFun := fun x => ⟨x.val.val / p, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro iunit
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).1 iunit
      (dvd_mul_right p i.val)
  · apply (Nat.div_lt_iff_lt_mul hp.pos).2
    simpa [pow_succ] using ZMod.val_lt x.val
  · intro i
    apply Fin.ext
    change ((p * i.val : ℕ) : ZMod (p ^ (k + 1))).val / p = i.val
    rw [ZMod.val_natCast_of_lt (by
      rw [pow_succ, mul_comm (p ^ k) p]
      exact Nat.mul_lt_mul_of_pos_left i.isLt hp.pos)]
    exact Nat.mul_div_cancel_left i.val hp.pos
  · intro x
    apply Subtype.ext
    change (((p * (x.val.val / p) : ℕ)) : ZMod (p ^ (k + 1))) = x.val
    have hd : p ∣ x.val.val := by
      by_contra hnd
      apply x.property
      rw [← ZMod.natCast_zmod_val x.val]
      exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).2 hnd
    rw [mul_comm p (x.val.val / p), Nat.div_mul_cancel hd, ZMod.natCast_zmod_val]

theorem normalized_direction_count (p k : ℕ) (hp : p.Prime) :
    Nat.card (ZMod (p ^ (k + 1)) ⊕
      {x : ZMod (p ^ (k + 1)) // ¬ IsUnit x}) = (p + 1) * p ^ k := by
  letI : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hn : Nat.card (ZMod (p ^ (k + 1))) = p ^ (k + 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have hm := Nat.card_congr (nonunitEquiv p k hp)
  rw [Nat.card_fin] at hm
  rw [Nat.card_sum, hn, ← hm, pow_succ]
  ring

end BurnsideRankTwo
