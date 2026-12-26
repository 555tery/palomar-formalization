module

public import Mathlib

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

theorem root_norm_sum {K : Type*} [Field K] [DecidableEq K] (z : K) (n : ℕ)
    (hn : z ^ n = 1) :
    (∑ i ∈ Finset.range n, z ^ i) = if z = 1 then (n : K) else 0 := by
  classical
  have telescope : ∀ m : ℕ,
      (∑ i ∈ Finset.range m, z ^ i) * (z - 1) = z ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  by_cases hz : z = 1
  · simp [hz]
  · rw [if_neg hz]
    have hz0 :
        (∑ i ∈ Finset.range n, z ^ i) * (z - 1) = 0 := by
      rw [telescope, hn, sub_self]
    exact (mul_eq_zero.mp hz0).resolve_right (sub_ne_zero.mpr hz)

theorem character_norm_eval {G K : Type*} [Group G] [Field K] [DecidableEq K]
    (χ : G →* K) (g : G) (n : ℕ) (hg : g ^ n = 1) :
    (∑ i ∈ Finset.range n, χ (g ^ i)) =
      if χ g = 1 then (n : K) else 0 := by
  simp only [map_pow]
  apply root_norm_sum
  rw [← map_pow, hg, map_one]

theorem weighted_character_norm_eval {G K : Type*} [Group G] [Field K] [DecidableEq K]
    (χ : G →* K) (g : G) (d n : ℕ) (hg : g ^ d = 1) (hdn : d ∣ n) :
    ((n / d : ℕ) : K) * (∑ i ∈ Finset.range d, χ (g ^ i)) =
      if χ g = 1 then (n : K) else 0 := by
  rw [character_norm_eval χ g d hg]
  split_ifs
  · rw [← Nat.cast_mul, Nat.div_mul_cancel hdn]
  · simp

end BurnsideRankTwo
