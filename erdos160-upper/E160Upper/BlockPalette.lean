module

public import E160Upper.Palette
public import E160Upper.BudgetParameters

/-!
# An explicit finite palette for the H = 3 construction
-/

@[expose] public section

namespace E160Upper

open Real

abbrev BlockPalette (S j k q m n D : ℕ) :=
  Palette S (5*k+1) m n (4^m) (hashCount k D) (2 * 2^(10^11*k))
    (listLen j) (binCount k q D)

theorem block_palette_budget {S j k q m n D : ℕ} (hS : S ≤ 10^12)
    (hj : 10 ≤ j) (hk : k = 2^j) (hq : q ≤ 7 * 4^k)
    (hm : m = k*j) (hn : n = 10^8*k^2) (hD : D = m*n) :
    (Fintype.card (BlockPalette S j k q m n D) : ℝ) ≤
      exp (5*((10:ℝ)^12)^3*D) := by
  have hk1 : 1 ≤ k := by rw [hk]; exact one_le_pow₀ (by norm_num)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk1
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hjk : (j:ℝ) ≤ k := by
    exact_mod_cast (show j ≤ k by rw [hk]; have := dyadic_lower hj; omega)
  have hD' : D = k*j*(10^8*k^2) := by rw [hD,hm,hn]
  have hm0 : 0 < m := by rw [hm]; positivity
  have hm' : (m:ℝ) = (k:ℝ)*j := by exact_mod_cast hm
  have hn' : (k:ℝ)^2 ≤ (n:ℝ) := by
    rw [hn]; push_cast
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have hB : log ((2 * 2^(10^11*k):ℕ):ℝ) ≤ (10:ℝ)^12*k := by
    rw [show (2 * 2^(10^11*k):ℕ) = 2^(10^11*k+1) by rw [pow_succ (2:ℕ) (10^11*k), mul_comm]]
    push_cast
    rw [log_pow]
    push_cast
    have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (by linarith)
  have hL : log ((4^m:ℕ):ℝ) ≤ (10:ℝ)^12*m := by
    push_cast
    rw [log_pow]
    have h4 : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]
    exact (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)).trans
      (by linarith [Nat.cast_nonneg (α:=ℝ) m])
  rw [show (D:ℝ) = (n:ℝ)*m by rw [hD,Nat.cast_mul,mul_comm]]
  exact palette_budget _ _ _ _ _ _ _ _ _ hm0 (by positivity)
    (by unfold hashCount; positivity) (by positivity) (by unfold binCount; positivity)
    hk' hj' hjk (by norm_num) (by exact_mod_cast hS) (by push_cast; linarith)
    hm' hn' (by unfold listLen; push_cast; linarith) hL
    ((hashCount_log hj hk hD').trans (by linarith)) hB
    ((binCount_log hj hk hD' hq).trans (by linarith))

end E160Upper

