module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic

/-!
# Concrete multilevel phase scales

Integer ceilings obey the required lower bound on q and simple uniform
upper bounds. Scales are expressed with nested square roots.
-/

@[expose] public section

namespace Erdos160

open Real

theorem large_log_scales {L : ℝ} (hL : (10:ℝ)^16 ≤ L) :
    1 ≤ log L ∧ 30000 * log L ≤ √L ∧ (log L)^2 ≤ √L := by
  let t := √(√(√L))
  have hlp : 0 < L := by linarith [(show (0:ℝ) < 10^16 by norm_num)]
  have ht0 : 0 ≤ t := sqrt_nonneg _
  have ht4 : t^4 = √L := by
    unfold t
    rw [show 4 = 2*2 by decide, pow_mul,
      sq_sqrt (sqrt_nonneg (√L)), sq_sqrt (sqrt_nonneg L)]
  have ht8 : t^8 = L := by
    rw [show 8 = 4*2 by decide, pow_mul, ht4, sq_sqrt hlp.le]
  have ht100 : (100:ℝ) ≤ t := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h ht0 (show 8 ≠ 0 by decide)
    rw [ht8] at hh
    norm_num at hh hL
    linarith
  have ht : 0 < t := by linarith
  have hlogT : log L = 8*log t := by rw [← ht8, log_pow]; norm_num
  have htlog : 0 ≤ log t := log_nonneg (by linarith)
  have hlo : (1:ℝ) ≤ log L := by
    have hh : log 2 ≤ log t := log_le_log (by norm_num) (by linarith)
    rw [hlogT]
    linarith [Real.log_two_gt_d9]
  have hhi : log L ≤ 8*t := by rw [hlogT]; linarith [log_le_sub_one_of_pos ht]
  have ht2 : (10000:ℝ) ≤ t^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht100) ht0]
  have ht3 : (1000000:ℝ) ≤ t^3 := by
    nlinarith [mul_le_mul_of_nonneg_right ht2 ht0,
      mul_le_mul_of_nonneg_left ht100 (show (0:ℝ) ≤ 10000 by norm_num)]
  have hb : (30000:ℝ)*(8*t) ≤ t^4 := by
    have hh := mul_le_mul_of_nonneg_right ht3 ht0
    nlinarith [mul_nonneg ht0 (show (0:ℝ) ≤ 760000 by norm_num)]
  have hc : (8*t)^2 ≤ t^4 := by
    have hx := mul_le_mul_of_nonneg_right ht2 (sq_nonneg t)
    nlinarith
  exact ⟨hlo, (mul_le_mul_of_nonneg_left hhi (by norm_num)).trans (ht4 ▸ hb),
    (pow_le_pow_left₀ (by linarith) hhi 2).trans (ht4 ▸ hc)⟩

theorem phase_ceils {L : ℝ} (hL : (10:ℝ)^16 ≤ L) :
    let q₁ : ℕ := ⌈√L⌉₊
    let q₂ : ℕ := ⌈√L / log L⌉₊
    30000 ≤ q₁ ∧ 30000 ≤ q₂ ∧
      √L ≤ (q₁ : ℝ) ∧ (q₁ : ℝ) ≤ 2*√L ∧
      √L/log L ≤ (q₂ : ℝ) ∧ (q₂ : ℝ) ≤ 2*√L/log L ∧
      (q₁ : ℝ)^2 ≤ 4*L ∧ (q₂ : ℝ)^2 ≤ 4*L := by
  dsimp only
  obtain ⟨hl, hsq, _⟩ := large_log_scales hL
  have hlp : 0 < log L := by linarith
  have hL0 : 0 ≤ L := by linarith [(show (0:ℝ) ≤ 10^16 by norm_num)]
  have hs : (30000:ℝ) ≤ √L := by linarith
  have hs' : (30000:ℝ) ≤ √L / log L := (le_div_iff₀ hlp).mpr hsq
  have c1 := Nat.le_ceil (√L)
  have c2 := Nat.le_ceil (√L/log L)
  have C1 : ((⌈√L⌉₊ : ℕ):ℝ) ≤ 2*√L :=
    (Nat.ceil_lt_add_one (sqrt_nonneg L)).le.trans (by linarith)
  have C2 : ((⌈√L/log L⌉₊ : ℕ):ℝ) ≤ 2*√L/log L :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ √L/log L)).le.trans (by rw [mul_div_assoc]; linarith)
  have h2s : 2*√L/log L ≤ 2*√L := (div_le_iff₀ hlp).mpr (by nlinarith [mul_nonneg (sqrt_nonneg L) (sub_nonneg.mpr hl)])
  refine ⟨by exact_mod_cast hs.trans c1, by exact_mod_cast hs'.trans c2, c1, C1, c2, C2, ?_, ?_⟩
  · have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) C1 2
    simpa only [mul_pow, sq_sqrt hL0, show (2:ℝ)^2=4 by norm_num] using hh
  · have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) (C2.trans h2s) 2
    simpa only [mul_pow, sq_sqrt hL0, show (2:ℝ)^2=4 by norm_num] using hh

end Erdos160

#print axioms Erdos160.phase_ceils
