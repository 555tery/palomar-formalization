module

public import Mathlib

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable {p : ℕ} [Fact p.Prime]

theorem slope_count (r s : ZMod p) :
    (∑ j : ZMod p, if s = r * j then (1 : ℤ) else 0) =
      if r = 0 then (if s = 0 then (p : ℤ) else 0) else 1 := by
  classical
  by_cases hr : r = 0
  · subst r
    by_cases hs : s = 0 <;> simp [hs, ZMod.card]
  · rw [if_neg hr]
    have hj : s = r * (s / r) := by
      rw [mul_comm, div_mul_cancel₀ _ hr]
    calc
      (∑ j : ZMod p, if s = r * j then (1 : ℤ) else 0) =
          (if s = r * (s / r) then (1 : ℤ) else 0) := by
        apply Finset.sum_eq_single (s / r)
        · intro b _ hb
          apply if_neg
          intro h
          apply hb
          exact mul_left_cancel₀ hr (h.symm.trans hj)
        · simp
      _ = 1 := if_pos hj

theorem slope_norm_identity (r s : ZMod p) :
    (∑ j : ZMod p, if s = r * j then (1 : ℤ) else 0) =
      1 + (if r = 0 ∧ s = 0 then (p : ℤ) else 0) -
        (if r = 0 then 1 else 0) := by
  rw [slope_count]
  by_cases hr : r = 0 <;> by_cases hs : s = 0 <;> simp [hr, hs]

theorem transfer_indicator {A : Type} (residue : A → ZMod p) :
    (∑ j : ZMod p, fun x : A × ZMod p =>
      if x.2 = residue x.1 * j then (1 : ℤ) else 0) =
      fun x => 1 + (if residue x.1 = 0 ∧ x.2 = 0 then (p : ℤ) else 0) -
        (if residue x.1 = 0 then 1 else 0) := by
  classical
  funext x
  simpa only [Finset.sum_apply] using slope_norm_identity (residue x.1) x.2

end BurnsideRankTwo
