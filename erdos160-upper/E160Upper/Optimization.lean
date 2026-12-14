module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Interpolation for the Erdős–Freud 4-term progression colouring problem

Use dyadic parameters `k = 2^j` and `m = k*j` blocks of size `A*k²`.
It suffices to find colourings whose log-length is at least `k⁴ j`
and whose log-palette is at most `C k³ j`. This module proves the
interpolation with an explicit factor 16; the finite construction is
a separate input here. All logarithms are natural.
-/

@[expose] public section

namespace E160Upper

open Filter Real

/-- A family of finite colourings on a cofinal sequence of scales.
Every endpoint is an actual interval size, not a density or average bound. -/
def UpperScales : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop,
    ∃ P : ℕ, ((2 : ℝ)^j)^4 * j ≤ log (P:ℝ) ∧
    ∃ K : ℕ, (K:ℝ) ≤ exp (C*((2:ℝ)^j)^3*j) ∧
    ∃ f : ℕ → Fin K, ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 3*d ≤ P →
      3 ≤ ({f a, f (a+d), f (a+2*d), f (a+3*d)} : Finset (Fin K)).card

private theorem log_two_floor : 1/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [log_inv] at h
  linarith

/-- Sufficient capacity of a digit cube. Neither primality nor oddness
of the base is needed in this estimate. -/
theorem capacity (q D j : ℕ) (hq : 4^(2^j:ℕ) ≤ q) (hD : (2^j)^3*j ≤ D) :
    ((2:ℝ)^j)^4*j ≤ log (↑(q^D):ℝ) := by
  have h4 : 1 ≤ log 4 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
    linarith [log_two_floor]
  have hq' : (4:ℝ)^(2^j:ℕ) ≤ (q:ℝ) := by exact_mod_cast hq
  have hqlog : (2:ℝ)^j ≤ log q := by
    have H := log_le_log (by positivity) hq'
    rw [log_pow] at H
    push_cast at H
    exact (le_mul_of_one_le_right (by positivity) h4).trans H
  have hD' : ((2:ℝ)^j)^3*j ≤ D := by exact_mod_cast hD
  rw [Nat.cast_pow, log_pow]
  calc
    _ = (((2:ℝ)^j)^3*j) * 2^j := by ring
    _ ≤ _ := mul_le_mul hD' hqlog (by positivity) (by positivity)

private noncomputable def scale (j : ℕ) : ℝ := ((2:ℝ)^j)^4 * j

private theorem scale_mono : Monotone scale := by
  intro i j hij
  exact mul_le_mul
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hij) 4)
    (Nat.cast_le.mpr hij) (by positivity) (by positivity)

private theorem choose_scale {x : ℝ} {a : ℕ} (h : scale a ≤ x) :
    ∃ s : ℕ, a ≤ s ∧ scale s ≤ x ∧ x < scale (s+1) := by
  have hex : ∃ j : ℕ, x < scale j := by
    obtain ⟨j,hj⟩ := exists_nat_gt x
    exact ⟨j,hj.trans_le (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))))⟩
  have ha : a < Nat.find hex := by
    by_contra! hle
    exact (Nat.find_spec hex).not_ge ((scale_mono hle).trans h)
  obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 by omega)
  refine ⟨s,by omega,le_of_not_gt (Nat.find_min hex (m:=s) (by omega)),?_⟩
  change x < scale s.succ
  rw [← hs]
  exact Nat.find_spec hex

private theorem interpolation {x : ℝ} {s : ℕ} (hs : 1 ≤ s) (h : scale s ≤ x) :
    ((2:ℝ)^(s+1))^3 * ((s+1:ℕ):ℝ) ≤
      16 * x ^ (3/4:ℝ) * log x ^ (1/4:ℝ) := by
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hpow : ((2:ℝ)^s)^4 ≤ x := (le_mul_of_one_le_right (by positivity) hs').trans h
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hpow
  have hlog : (s:ℝ) ≤ log x := by
    have h₁ := log_le_log (by positivity) hpow
    rw [log_pow, log_pow] at h₁
    push_cast at h₁
    nlinarith [log_two_floor]
  have hx4 : (x ^ (3/4:ℝ))^4 = x^3 := by
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num
  have hlog4 : (log x ^ (1/4:ℝ))^4 = log x := by
    rw [← Real.rpow_mul_natCast (show 0 ≤ log x by linarith)]
    norm_num
  have hroot : ((2:ℝ)^s)^3 * s ≤ x ^ (3/4:ℝ) * log x ^ (1/4:ℝ) := by
    have hln : 0 ≤ log x := by linarith
    apply le_of_pow_le_pow_left₀ (n:=4) (by norm_num) (by positivity)
    rw [mul_pow (x ^ (3/4:ℝ)),hx4,hlog4]
    calc
      _ = (scale s)^3 * (s:ℝ) := by unfold scale; ring
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by unfold scale; positivity) h 3)
        hlog (by positivity) (by positivity)
  rw [pow_succ, Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ (2^s * (2:ℝ))^3 * (2 * s) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 16 * ((2^s : ℝ)^3 * s) := by ring
    _ ≤ _ := by rw [mul_assoc (16:ℝ)]; exact mul_le_mul_of_nonneg_left hroot (by norm_num)

/-- Restrict a sufficiently long member of the sequence to the requested
interval. The loss of one dyadic step is at most 16. -/
theorem upper_of_scales (h : UpperScales) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∃ k : ℕ, (k : ℝ) ≤ exp (C * log (N:ℝ) ^ (3/4:ℝ) *
        log (log (N:ℝ)) ^ (1/4:ℝ)) ∧
      ∃ f : ℕ → Fin k, ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 3*d ≤ N →
        3 ≤ ({f a, f (a+d), f (a+2*d), f (a+3*d)} : Finset (Fin k)).card := by
  obtain ⟨C,hC,hseq⟩ := h
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp hseq
  refine ⟨C*16,by positivity,?_⟩
  have hlim : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_ge_atTop (scale (j₀+1))),
    eventually_ge_atTop (1:ℕ)] with N hN hN₁
  obtain ⟨s,hs,hlo,hhi⟩ := choose_scale (x := log (N:ℝ)) hN
  obtain ⟨P,hP,k,hk,f,hf⟩ := hj₀ (s+1) (by omega)
  have hnp : N ≤ P := by
    by_contra! hlt
    have hpos : 0 < log (P:ℝ) := lt_of_le_of_lt
      (log_nonneg (by exact_mod_cast hN₁)) (hhi.trans_le hP)
    have hPP : 0 < P := by
      by_contra! hz
      have hzero : P = 0 := by omega
      simp [hzero] at hpos
    exact (hhi.trans_le hP).not_ge (log_le_log (by positivity) (by exact_mod_cast hlt.le))
  refine ⟨k,hk.trans (exp_le_exp.mpr ?_),f,fun a d ha hd hb => hf a d ha hd (hb.trans hnp)⟩
  calc
    _ = C * (((2:ℝ)^(s+1))^3 * ((s+1:ℕ):ℝ)) := by ring
    _ ≤ C * (16 * log (N:ℝ) ^ (3/4:ℝ) * log (log (N:ℝ)) ^ (1/4:ℝ)) :=
      mul_le_mul_of_nonneg_left (interpolation (by omega) hlo) hC.le
    _ = _ := by ring

end E160Upper

