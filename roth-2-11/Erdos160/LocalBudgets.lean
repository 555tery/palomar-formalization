module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

/-!
# Concrete local rank and radius budgets for the four density regimes

The premises are the actual output estimates for sampling/collisions and
for the local Chang construction. The loss is deliberately conservative
to allow the already checked variants of Bohr volume and regularity.
-/

@[expose] public section

namespace Erdos160

open Real

theorem cheap_rank_budget {L R : ℝ} (hL : 1 ≤ L)
    (hR : R ≤ 8 * (10000 * √L)^2 * (2+10^6 * L^2) + 1) :
    R ≤ 10^40 * L^3 := by
  have hL0 : 0 ≤ L := by linarith
  have hs : (10000 * √L)^2 = 10^8 * L := by rw [mul_pow, sq_sqrt hL0]; norm_num
  rw [hs] at hR
  have hmon : L ≤ L^3 := by
    simpa using pow_le_pow_right₀ hL (show 1 ≤ 3 by decide)
  nlinarith

theorem first_rank_budget {L m R : ℝ} (hL : 1 ≤ L)
    (hm : m ≤ 10^29 * (√L)^3)
    (hR : R ≤ 32 * (3+10^6 * m * L^2) + 1) :
    R ≤ 10^40 * (√L)^7 := by
  have hL0 : 0 ≤ L := by linarith
  have hS : 1 ≤ √L := one_le_sqrt.mpr hL
  have hpow : 1 ≤ (√L)^7 := one_le_pow₀ hS
  have hp : (√L)^7 = (√L)^3 * L^2 := by
    nth_rw 1 [show 7 = 3+2*2 by decide, pow_add, pow_mul, sq_sqrt hL0]
  have hcmp := mul_le_mul_of_nonneg_right hm (sq_nonneg L)
  rw [mul_assoc, ← hp] at hcmp
  nlinarith

theorem second_rank_budget {L m R : ℝ} (hL : 1 ≤ L) (hl : 1 ≤ log L)
    (hm : m ≤ 10^29 * (√L)^3 * log L)
    (hR : R ≤ 32 * (3+10^6 * m * L^2) + 1) :
    R ≤ 10^40 * (√L)^7 * log L := by
  have hL0 : 0 ≤ L := by linarith
  have hS : 1 ≤ √L := one_le_sqrt.mpr hL
  have hpow : 1 ≤ (√L)^7 := one_le_pow₀ hS
  have hp : (√L)^7 = (√L)^3 * L^2 := by
    nth_rw 1 [show 7 = 3+2*2 by decide, pow_add, pow_mul, sq_sqrt hL0]
  have hcmp := mul_le_mul_of_nonneg_right hm (sq_nonneg L)
  rw [show 10^29 * (√L)^3 * log L * L^2 = 10^29 * ((√L)^3 * L^2) * log L by ring,
    ← hp] at hcmp
  nlinarith [mul_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr hl)]

theorem heavy_rank_budget {L m R : ℝ} (hL : 1 ≤ L)
    (hm : m ≤ 10^26 * L^2)
    (hR : R ≤ 32 * (3+10^6 * m * L^2) + 1) :
    R ≤ 10^40 * L^4 := by
  have hCmp := mul_le_mul_of_nonneg_right hm (sq_nonneg L)
  have hPow : 1 ≤ L^4 := one_le_pow₀ hL
  nlinarith

/-- Two shrink stages: through the nested regular neighborhoods and through
local Chang. The slightly stronger denominator in the first premise works
for any of the four branches, because D rather than D₀ only loses less. -/
theorem compose_radius_budget {ρ r r' d L t : ℝ}
    (hρ : 0 ≤ ρ) (hd : 1 ≤ d) (hL : 1 ≤ L) (ht : 0 < t)
    (hcap : t ≤ 10^40 * L^4)
    (h1 : ρ ≤ r * (10^54 * d^4 * L^2)) (h2 : r ≤ r' * (10^13 * d^2 * t)) :
    ρ ≤ r' * (10^120 * (d*L)^6) := by
  have hd0 : 0 ≤ d := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hr0 : 0 ≤ r := by
    have hpos : (0:ℝ) < 10^54 * d^4 * L^2 := by positivity
    exact nonneg_of_mul_nonneg_left (hρ.trans h1) hpos
  have hr'0 : 0 ≤ r' := by
    have hpos : (0:ℝ) < 10^13 * d^2 * t := by positivity
    exact nonneg_of_mul_nonneg_left (hr0.trans h2) hpos
  calc
    ρ ≤ r * (10^54 * d^4 * L^2) := h1
    _ ≤ (r' * (10^13 * d^2 * t)) * (10^54 * d^4 * L^2) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = r' * (10^67 * d^6 * L^2 * t) := by ring
    _ ≤ r' * (10^67 * d^6 * L^2 * (10^40 * L^4)) := by gcongr
    _ = r' * (10^107 * (d*L)^6) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by norm_num : (10:ℝ)^107 ≤ 10^120) (by positivity)) hr'0


/-- Converts the exact collision output to the logarithm in Chang's lemma. -/
theorem collision_log_bound {ξ w : ℝ} {m : ℕ} (hξ : 0 < ξ) (hw : 0 < w)
    (hcoll : (1/2:ℝ) * w^m ≤ ξ) :
    log (4/ξ) ≤ log 8 - (m : ℝ) * log w := by
  have hh := log_le_log (show (0:ℝ) < (1/2:ℝ)*w^m by positivity) hcoll
  rw [log_mul (by norm_num) (pow_ne_zero _ hw.ne'), log_pow] at hh
  rw [log_div (by norm_num) hξ.ne']
  have h8 : log 8 = log 4 - log ((1:ℝ)/2) := by
    rw [← log_div (by norm_num : (4:ℝ) ≠ 0) (by norm_num : (1/2:ℝ) ≠ 0)]
    norm_num
  linarith

/-- Ceiling in the main sampler, m = ceil(64 * 10^18 * v) with
v = 10^9 L²/q, retains slack for the rank estimate. -/
theorem main_sampler_ceiling {L q : ℝ} (hL : 1 ≤ L) (hq : 0 < q)
    (hs : q ≤ L^2) :
    (⌈64 * (10:ℝ)^18 * (10^9 * L^2/q)⌉₊ : ℝ) ≤ 10^29 * L^2/q := by
  have hL0 : 0 ≤ L := by linarith
  have hx : 0 ≤ 64 * (10:ℝ)^18 * (10^9 * L^2/q) := by positivity
  have hCeil := (Nat.ceil_lt_add_one hx).le
  refine hCeil.trans ?_
  rw [show 64 * (10:ℝ)^18 * (10^9 * L^2/q) + 1 =
    (64 * 10^27 * L^2 + q)/q by field_simp]
  apply div_le_div_of_nonneg_right _ hq.le
  nlinarith [sq_nonneg L]

theorem heavy_sampler_ceiling {L : ℝ} (hL : 1 ≤ L) :
    (⌈64 * (10:ℝ)^18 * (10^6 * L^2)⌉₊ : ℝ) ≤ 10^26 * L^2 := by
  have hL0 : 0 ≤ L := by linarith
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  nlinarith [one_le_pow₀ (n := 2) hL]

theorem first_sample_profile {L q m : ℝ} (hL : 1 ≤ L)
    (hq : √L ≤ q) (hm : m ≤ 10^29 * L^2 / q) : m ≤ 10^29 * (√L)^3 := by
  have hL0 : 0 ≤ L := by linarith
  have hs : 0 < √L := sqrt_pos.mpr (by linarith)
  have hc : 10^29 * L^2 / q ≤ 10^29 * L^2 / √L :=
    div_le_div_of_nonneg_left (by positivity) hs hq
  refine hm.trans (hc.trans_eq ?_)
  rw [div_eq_iff hs.ne']
  rw [mul_assoc, ← pow_succ, show 3+1 = 2*2 by decide, pow_mul, sq_sqrt hL0]

theorem second_sample_profile {L q m : ℝ} (hL : 1 ≤ L) (hl : 0 < log L)
    (hq : √L/log L ≤ q) (hm : m ≤ 10^29 * L^2 / q) :
    m ≤ 10^29 * (√L)^3 * log L := by
  have hL0 : 0 ≤ L := by linarith
  have hs : 0 < √L := sqrt_pos.mpr (by linarith)
  have hsd := div_pos hs hl
  have hc : 10^29 * L^2 / q ≤ 10^29 * L^2 / (√L/log L) :=
    div_le_div_of_nonneg_left (by positivity) hsd hq
  refine hm.trans (hc.trans_eq ?_)
  rw [div_div_eq_mul_div, div_eq_iff hs.ne',
    show ((10^29 : ℝ) * √L ^ 3 * log L) * √L = 10^29 * √L ^ (2*2) * log L by ring,
    pow_mul, sq_sqrt hL0]

end Erdos160

#print axioms Erdos160.cheap_rank_budget
#print axioms Erdos160.first_rank_budget
#print axioms Erdos160.second_rank_budget
#print axioms Erdos160.heavy_rank_budget
#print axioms Erdos160.compose_radius_budget
