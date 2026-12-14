module

public import E160Upper.Optimization

/-!
# Palette size and dyadic parameter checks

The numerical factors from the digit tags and the norm use at most
`exp (400*D)` colours. This leaves the finite block palette to be bounded
by the geometric construction.
-/

@[expose] public section

namespace E160Upper

open Filter Real

theorem digit_palette {k D q b : ℕ} {C : ℝ} (hk : 1 ≤ k)
    (hkD : k ≤ D) (hq : q ≤ 7 * 4^k) (hb : (b:ℝ) ≤ exp (C*D)) :
    ((288^D * (D*q^2+1) * b : ℕ):ℝ) ≤ exp ((C+400)*D) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hkD' : (k:ℝ) ≤ D := by exact_mod_cast hkD
  have h4 : (4:ℝ) ≤ exp 4 := by linarith [add_one_le_exp 4]
  have h7 : (7:ℝ) ≤ exp 7 := by linarith [add_one_le_exp 7]
  have he : (q:ℝ) ≤ exp (11*D) := by
    calc
      _ ≤ 7 * (4:ℝ)^k := by exact_mod_cast hq
      _ ≤ exp 7 * (exp 4)^k := mul_le_mul h7 (pow_le_pow_left₀ (by norm_num) h4 k)
        (by positivity) (by positivity)
      _ = exp (7 + k * 4) := by rw [← exp_nat_mul,exp_add]
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  have he2 : (D:ℝ)*q^2+1 ≤ exp (23*D) := by
    have hu := pow_le_pow_left₀ (by positivity) he 2
    have hv : (1:ℝ) ≤ exp (11*D)^2 := one_le_pow₀ (one_le_exp_iff.mpr (by positivity))
    calc
      _ ≤ (D:ℝ)*exp (11*D)^2 + 1 := add_le_add_left (mul_le_mul_of_nonneg_left hu (by positivity)) 1
      _ ≤ ((D:ℝ)+1)*exp (11*D)^2 := by linarith
      _ ≤ exp D * exp (11*D)^2 := mul_le_mul_of_nonneg_right (add_one_le_exp _) (by positivity)
      _ = _ := by rw [sq,← exp_add,← exp_add]; congr 1; ring
  have ht : (288:ℝ)^D ≤ exp (D*288) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 288]) _
  push_cast
  calc
    _ ≤ exp (D*288) * exp (23*D) * exp (C*D) :=
      mul_le_mul (mul_le_mul ht he2 (by positivity) (by positivity)) hb
        (by positivity) (by positivity)
    _ ≤ _ := by rw [← exp_add,← exp_add]; exact exp_le_exp.mpr (by linarith)

theorem scales_of_digit_palette (C : ℝ) (hC : 0 < C)
    (hseq : ∀ᶠ j : ℕ in atTop, ∃ q D b : ℕ,
      4^(2^j:ℕ) ≤ q ∧ q ≤ 7*4^(2^j:ℕ) ∧ D = 2^j*j*(10^8*(2^j)^2) ∧
      (b:ℝ) ≤ exp (C*D) ∧
      ∃ f : ℕ → Fin (288^D * (D*q^2+1) * b), ∀ a d : ℕ,
        1 ≤ a → 0 < d → a + 3*d ≤ q^D →
        3 ≤ ({f a, f (a+d), f (a+2*d), f (a+3*d)} :
          Finset (Fin (288^D * (D*q^2+1) * b))).card) :
    UpperScales := by
  refine ⟨(C+400)*10^8,by positivity,?_⟩
  filter_upwards [hseq,eventually_ge_atTop (1:ℕ)] with j h hj
  obtain ⟨q,D,b,hq,hq',hD,hb,f,hf⟩ := h
  have hk : 1 ≤ (2^j:ℕ) := one_le_pow₀ (by norm_num)
  have hd : (2^j)^3*j ≤ D := by
    rw [hD,show (2^j*j*(10^8*(2^j)^2) : ℕ) = 10^8*((2^j)^3*j) by ring]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have hkd : 2^j ≤ D := by
    exact le_trans (le_trans (le_self_pow₀ hk (by norm_num : (3:ℕ) ≠ 0))
      (le_mul_of_one_le_right (by positivity) hj)) hd
  refine ⟨q^D, capacity _ _ _ hq hd, 288^D * (D*q^2+1) * b,
    (digit_palette hk hkd hq' hb).trans ?_, f, hf⟩
  rw [hD]
  push_cast
  exact exp_le_exp.mpr (by exact le_of_eq (by ring))

/-- A coarse lower bound allowing logarithmic factors in the scales. -/
theorem dyadic_lower {j : ℕ} (hj : 10 ≤ j) : 2*j+10 ≤ (2:ℕ)^j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j _ ih =>
    rw [pow_succ]
    omega

theorem dimension_upper {D j : ℕ} (hj : 10 ≤ j)
    (hD : D = 2^j*j*(10^8*(2^j)^2)) :
    D ≤ 2^(27+4*j) := by
  have h : j ≤ 2^j := by have := dyadic_lower hj; omega
  rw [hD]
  calc
    _ ≤ 2^j * 2^j * (2^27 * (2^j)^2) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h)
        (Nat.mul_le_mul_right _ (by norm_num : (10:ℕ)^8 ≤ 2^27))
    _ = _ := by
      rw [← pow_mul,← pow_add,← pow_add,← pow_add]; congr 1; omega

/-- Enough base-4 scales to detect every nonzero digit direction. -/
theorem scales_capacity {D j q : ℕ} (hj : 10 ≤ j)
    (hD : D = 2^j*j*(10^8*(2^j)^2)) (hq : q ≤ 7 * 4^(2^j:ℕ)) :
    D^2 * 2^j * q ≤ 4^(5*(2^j:ℕ)) := by
  have h : 2*j+10 ≤ 2^j := dyadic_lower hj
  have hq' := hq.trans (Nat.mul_le_mul_right _ (by norm_num : (7:ℕ) ≤ 2^3))
  calc
    _ ≤ (2^(27+4*j))^2 * 2^j * (2^3 * 4^(2^j:ℕ)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (dimension_upper hj hD) _)) hq'
    _ ≤ _ := by
      rw [show (4:ℕ) = 2^2 by norm_num,← pow_mul,← pow_mul,← pow_mul,
        ← pow_add,← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)

end E160Upper

