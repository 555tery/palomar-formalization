module

public import E160Upper.DigitPalette
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp

/-!
# Concrete counts for hashing, hitting and quantization

There is one shared list per transformed point across all the scales.
The bin radius includes a factor `10^6` to cover both the grid size and the
rounding loss at the minimum scale `1/D`.
-/

@[expose] public section

namespace E160Upper

open Real

def hashCount (k D : ℕ) : ℕ := (2*k+3)*D+1

def listLen (j : ℕ) : ℕ := 32*50*j

def radiusBins (k q D : ℕ) : ℕ := 10^6*k^2*q*D^2

def binCount (k q D : ℕ) : ℕ := 2 * radiusBins k q D + 1

theorem hash_cost {q k D : ℕ} (hq : q ≤ 7 * 4^k) : q^D < 2 ^ hashCount k D := by
  have h : q ≤ 2^(2*k+3) := by
    rw [pow_add,pow_mul, mul_comm,show (2:ℕ)^2 = 4 by norm_num]
    exact hq.trans (Nat.mul_le_mul_right _ (by norm_num))
  rw [hashCount,pow_succ,pow_mul]
  have h1 := Nat.pow_le_pow_left h D
  have h2 : 0 < (2^(2*k+3))^D := by positivity
  omega

theorem hitting_cost {k D j : ℕ} (hj : 10 ≤ j) (hk : k = 2^j)
    (hD : D = k*j*(10^8*k^2)) :
    ((5*k+1:ℕ):ℝ) * ((k*D:ℕ):ℝ) * exp (-(listLen j:ℝ)/32) < 1 := by
  subst k
  have hk : (1:ℕ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have hc : (5*2^j+1)*(2^j*D) ≤ (2:ℕ)^(30+6*j) := by
    calc
      _ ≤ (2^3 * 2^j) * (2^j * 2^(27+4*j)) :=
        Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_left _ (dimension_upper hj hD))
      _ = _ := by rw [← pow_add,← pow_add,← pow_add]; congr 1; omega
  have hc' : ((((5*2^j+1)*(2^j*D)):ℕ):ℝ) ≤ exp ((30+6*j:ℕ):ℝ) := by
    calc
      _ ≤ (2:ℝ)^(30+6*j:ℕ) := by exact_mod_cast hc
      _ ≤ exp 1 ^ (30+6*j:ℕ) := pow_le_pow_left₀ (by norm_num)
        (by linarith [add_one_le_exp 1]) _
      _ = _ := by rw [← exp_nat_mul,mul_one]
  rw [← Nat.cast_mul]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc' (exp_pos _).le) ?_
  rw [← exp_add,exp_lt_one_iff,listLen]
  push_cast
  linarith [show (10:ℝ) ≤ j by exact_mod_cast hj]

theorem hashCount_log {k D j : ℕ} (hj : 10 ≤ j) (hk : k = 2^j)
    (hD : D = k*j*(10^8*k^2)) :
    log (hashCount k D:ℝ) ≤ 100 * k := by
  subst k
  have hk : (1:ℕ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have hD1 : 0 < D := by rw [hD]; positivity
  have hc : hashCount (2^j) D ≤ 2^(30+5*j) := by
    calc
      _ ≤ (2^3 * 2^j) * D := by
        unfold hashCount
        have h1 : (2*2^j+3+1)*D ≤ (2^3*2^j)*D := Nat.mul_le_mul_right _ (by norm_num; omega)
        rw [add_mul _ 1,one_mul] at h1
        omega
      _ ≤ (2^3 * 2^j) * 2^(27+4*j) :=
        Nat.mul_le_mul_left _ (dimension_upper hj hD)
      _ = _ := by rw [← pow_add,← pow_add]; congr 1; omega
  have hjk : 30+5*j ≤ 100*(2:ℕ)^j := by have := dyadic_lower hj; omega
  have hx : (0:ℝ) < hashCount (2^j) D := by unfold hashCount; positivity
  have hh : (hashCount (2^j) D:ℝ) ≤ (2:ℝ)^(30+5*j:ℕ) := by exact_mod_cast hc
  refine (log_le_log hx hh).trans ?_
  rw [log_pow]
  calc
    _ ≤ ((30+5*j:ℕ):ℝ)*1 :=
      mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by
        linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]) (Nat.cast_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact_mod_cast hjk

theorem binCount_log {k D j q : ℕ} (hj : 10 ≤ j) (hk : k = 2^j)
    (hD : D = k*j*(10^8*k^2)) (hq : q ≤ 7 * 4^k) :
    log (binCount k q D:ℝ) ≤ 100 * k := by
  subst k
  have hq' := hq.trans (Nat.mul_le_mul_right _ (by norm_num : (7:ℕ) ≤ 2^3))
  have hr : radiusBins (2^j) q D ≤ 2^(77+10*j+2*2^j) := by
    calc
      _ ≤ 2^20*(2^j)^2*(2^3*4^(2^j:ℕ))*(2^(27+4*j))^2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num : (10:ℕ)^6 ≤ 2^20)) hq')
          (Nat.pow_le_pow_left (dimension_upper hj hD) _)
      _ = _ := by
        rw [show (4:ℕ) = 2^2 by norm_num,← pow_mul,← pow_mul,← pow_mul,
          ← pow_add,← pow_add,← pow_add,← pow_add]
        congr 1; omega
  have hc : binCount (2^j) q D ≤ 2^(79+10*j+2*2^j) := by
    calc
      _ ≤ 2^2*2^(77+10*j+2*2^j) := by
        have h : 0 < (2:ℕ)^(77+10*j+2*2^j) := by positivity
        unfold binCount
        norm_num; omega
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hjk : 79+10*j+2*2^j ≤ 100*(2:ℕ)^j := by have := dyadic_lower hj; omega
  have hx : (0:ℝ) < binCount (2^j) q D := by unfold binCount; positivity
  have hh : (binCount (2^j) q D:ℝ) ≤ (2:ℝ)^(79+10*j+2*2^j:ℕ) := by exact_mod_cast hc
  refine (log_le_log hx hh).trans ?_
  rw [log_pow]
  calc
    _ ≤ ((79+10*j+2*2^j:ℕ):ℝ)*1 :=
      mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by
        linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]) (Nat.cast_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact_mod_cast hjk

/-- Outside the working range we still give a total map into the same
alphabet. On the working range the truncation and the modulus are vacuous. -/
noncomputable def fineBin (k q D : ℕ) (η x : ℝ) : Fin (binCount k q D) :=
  ⟨(⌊x/η⌋ + ↑(radiusBins k q D)).toNat % (binCount k q D),
    Nat.mod_lt _ (by unfold binCount; positivity)⟩

private theorem floor_bounds {k q D : ℕ} {η x : ℝ} (hk : 0 < k) (hD : 0 < D)
    (hη : ((1/10000 : ℝ)*(1/(k:ℝ)^2))*(1/(D:ℝ))/48 ≤ η)
    (hx : |x| ≤ q*√(D:ℝ)) :
    -(radiusBins k q D:ℤ) ≤ ⌊x/η⌋ ∧ ⌊x/η⌋ ≤ (radiusBins k q D:ℤ) := by
  have hp : 0 < η := lt_of_lt_of_le (by positivity) hη
  have hD1 : (1:ℝ) ≤ D := by exact_mod_cast hD
  have h : |x/η| ≤ (radiusBins k q D:ℝ) := by
    rw [abs_div, abs_of_pos hp,div_le_iff₀ hp]
    refine hx.trans ((mul_le_mul_of_nonneg_left
      (sqrt_le_self_iff.mpr (Or.inr hD1)) (Nat.cast_nonneg _)).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg _))
    calc
      _ = (480000 * (k:ℝ)^2 * q * D^2) *
          ((1/10000 : ℝ)*(1/(k:ℝ)^2)*(1/(D:ℝ))/48) := by
        field_simp
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        unfold radiusBins
        push_cast
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))
          (by positivity)
  have hlo := (abs_le.mp h).1
  have hhi := (abs_le.mp h).2
  constructor
  · rw [Int.le_floor]
    push_cast
    exact hlo
  · simpa only [Int.floor_natCast] using Int.floor_le_floor hhi

theorem fineBin_identifies {k q D : ℕ} {η x y : ℝ} (hk : 0 < k) (hD : 0 < D)
    (hη : ((1/10000 : ℝ)*(1/(k:ℝ)^2))*(1/(D:ℝ))/48 ≤ η)
    (hx : |x| ≤ q*√(D:ℝ)) (hy : |y| ≤ q*√(D:ℝ))
    (he : fineBin k q D η x = fineBin k q D η y) :
    ⌊x/η⌋ = ⌊y/η⌋ := by
  have hx' := floor_bounds hk hD hη hx
  have hy' := floor_bounds hk hD hη hy
  rw [fineBin,fineBin,Fin.mk.injEq,binCount,
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at he
  omega

end E160Upper

