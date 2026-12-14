module

public import Erdos160.PhaseScales
public import Erdos160.LocalBudgets

/-!
# Sample size bounds at the three terminal phase scales
-/

@[expose] public section

namespace Erdos160

open Real

theorem sampler_scales {L : ℝ} (hL : (10:ℝ)^16 ≤ L) :
    let q₁ : ℕ := ⌈√L⌉₊
    let q₂ : ℕ := ⌈√L / log L⌉₊
    let v₁ : ℝ := 10^9 * L^2/q₁
    let v₂ : ℝ := 10^9 * L^2/q₂
    let v₃ : ℝ := 10^6 * L^2
    1 ≤ q₁ ∧ 1 ≤ q₂ ∧ 15 ≤ v₁ ∧ 15 ≤ v₂ ∧ 15 ≤ v₃ ∧
    (⌈64*(10:ℝ)^18*v₁⌉₊ : ℝ) ≤ 10^29 * (√L)^3 ∧
    (⌈64*(10:ℝ)^18*v₂⌉₊ : ℝ) ≤ 10^29 * (√L)^3*log L ∧
    (⌈64*(10:ℝ)^18*v₃⌉₊ : ℝ) ≤ 10^26 * L^2 := by
  obtain ⟨h1,h2,h1',h1'',h2',h2'',_,_⟩ := phase_ceils hL
  obtain ⟨hlog,_,_⟩ := large_log_scales hL
  have hL4 : 4 ≤ L := by linarith [(show (4:ℝ) ≤ 10^16 by norm_num)]
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hh : 2*√L ≤ L^2 := by
    have hs2 : (2:ℝ) ≤ √L := by
      exact le_sqrt_of_sq_le (by nlinarith)
    nlinarith [mul_nonneg (sqrt_nonneg L) (sub_nonneg.mpr hs2),
      sq_sqrt hL0,mul_nonneg hL0 (sub_nonneg.mpr hL1)]
  have hh' : 2*√L/log L ≤ L^2 := by
    apply (div_le_iff₀ (by linarith : 0 < log L)).mpr
    exact hh.trans (by nlinarith [mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hlog)])
  have hq1 := h1''.trans hh
  have hq2 := h2''.trans hh'
  have p1 : 0 < ((⌈√L⌉₊:ℕ):ℝ) := by exact_mod_cast (show 0 < ⌈√L⌉₊ by omega)
  have p2 : 0 < ((⌈√L/log L⌉₊:ℕ):ℝ) := by exact_mod_cast (show 0 < ⌈√L/log L⌉₊ by omega)
  have hv (r : ℝ) (hr : 0 < r) (hr' : r ≤ L^2) : 15 ≤ 10^9 * L^2 / r := by
    apply (le_div_iff₀ hr).2
    nlinarith
  dsimp only
  exact ⟨by omega, by omega, hv _ p1 hq1, hv _ p2 hq2,
    by nlinarith [one_le_pow₀ (n := 2) hL1],
    first_sample_profile hL1 h1' (main_sampler_ceiling hL1 p1 hq1),
    second_sample_profile hL1 (by linarith) h2' (main_sampler_ceiling hL1 p2 hq2),
    heavy_sampler_ceiling hL1⟩

end Erdos160

#print axioms Erdos160.sampler_scales
