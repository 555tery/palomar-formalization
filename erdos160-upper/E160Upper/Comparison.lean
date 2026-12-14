module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Comparing growth rates

The thin-shell target is smaller than the earlier subpolynomial
colouring majorant for the four-term problem. These limit identities
are independent of any existence or optimality result for colourings.
-/

@[expose] public section

namespace E160Upper

open Asymptotics Filter Real


/-- The ratio of the two log-palette bounds tends to zero. -/
theorem exponent_comparison :
    (fun x : ℝ => x ^ (3/4:ℝ) * log x ^ (1/4:ℝ)) =o[atTop]
      (fun x => x / log x) := by
  have h := (isLittleO_log_rpow_rpow_atTop (5/4) (by norm_num : (0:ℝ)<1/4)).mul_isBigO
    (isBigO_refl (fun x : ℝ => x ^ (3/4:ℝ) / log x) atTop)
  refine h.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    have hl := log_pos hx
    rw [show (5/4:ℝ) = 1/4+1 by norm_num,rpow_add hl,rpow_one]
    field_simp
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [← mul_div_assoc,← rpow_add hx,show (1/4:ℝ) + 3/4 = 1 by norm_num,rpow_one]


private theorem div_log_grows : Tendsto (fun x : ℝ => x / log x) atTop atTop := by
  have ht := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
  have hp : Tendsto (fun x : ℝ => log x / x) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [rpow_one] using ht,?_⟩
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact div_pos (log_pos hx) (zero_lt_one.trans hx)
  simpa only [Pi.inv_def,inv_div] using hp.inv_tendsto_nhdsGT_zero

/-- For any fixed positive coefficient on the earlier scale, even a
large fixed coefficient on the new scale gives a smaller majorant
asymptotically. This is not a finite-colouring comparison. -/
theorem davis_comparison (C : ℝ) {B : ℝ} (hB : 0 < B) :
    (fun N : ℕ => exp (C * log (N:ℝ) ^ (3/4:ℝ) * log (log (N:ℝ)) ^ (1/4:ℝ))) =o[atTop]
      (fun N => exp (B * (log (N:ℝ) / log (log (N:ℝ))))) := by
  have hB' : 0 < B/2 := by positivity
  have he : Tendsto (fun x : ℝ =>
      B * (x / log x) - C * x ^ (3/4:ℝ) * log x ^ (1/4:ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (div_log_grows.const_mul_atTop hB')
    filter_upwards [(exponent_comparison.const_mul_left C).def hB',
      eventually_gt_atTop (1:ℝ)] with x hx h'
    have hpos := div_pos (zero_lt_one.trans h') (log_pos h')
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos] at hx
    have hu := (le_abs_self _).trans hx
    linarith only [hu]
  have ht : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply IsLittleO.of_tendsto_div_atTop
  simpa only [Function.comp_def,exp_sub] using tendsto_exp_atTop.comp (he.comp ht)



/-- The subpolynomial target beats every fixed positive power, in
particular those in the base-19, Hunter and Shi–Dong bounds. -/
theorem power_comparison (C : ℝ) {a : ℝ} (ha : 0 < a) :
    (fun N : ℕ => exp (C * log (N:ℝ) ^ (3/4:ℝ) * log (log (N:ℝ)) ^ (1/4:ℝ))) =o[atTop]
      (fun N => (N:ℝ)^a) := by
  refine (davis_comparison C ha).trans_isBigO ?_
  have ht : Tendsto (fun N : ℕ => log (log (N:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine IsBigO.of_bound 1 ?_
  filter_upwards [ht.eventually (eventually_ge_atTop (1:ℝ)),eventually_ge_atTop (1:ℕ)]
    with N hn hN
  have hp : (1:ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.norm_eq_abs, Real.norm_eq_abs,abs_of_pos (exp_pos _),
    abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hp) _), one_mul,
    Real.rpow_def_of_pos (zero_lt_one.trans_le hp),mul_comm _ a]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (div_le_self (log_nonneg hp) hn) ha.le)

end E160Upper
