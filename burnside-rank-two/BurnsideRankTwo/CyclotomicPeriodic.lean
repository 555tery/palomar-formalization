module

public import Mathlib

@[expose] public section

namespace BurnsideRankTwo

open Polynomial
open scoped BigOperators Polynomial

theorem primitive_eval_zero_iff_cyclotomic_dvd {K : Type*} [Field K] [CharZero K]
    {ζ : K} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 0<n) (P : ℤ[X]) :
    aeval ζ P = 0 ↔ cyclotomic n ℤ ∣ P := by
  rw [cyclotomic_eq_minpoly hζ hn]
  constructor
  · exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hn)
  · rintro ⟨Q,rfl⟩
    rw [map_mul, minpoly.aeval, zero_mul]

theorem cyclotomic_prime_power_degree (p k : ℕ) (hp : p.Prime) :
    (cyclotomic (p^(k+1)) ℤ).natDegree = p^k*(p-1) := by
  rw [natDegree_cyclotomic, Nat.totient_prime_pow hp (Nat.zero_lt_succ k)]
  simp

theorem cyclotomic_factor_degree_lt (p k : ℕ) (hp : p.Prime) (P Q : ℤ[X])
    (hdeg : P.natDegree < p^(k+1))
    (hfactor : P = cyclotomic (p^(k+1)) ℤ * Q) :
    Q.natDegree < p^k := by
  by_cases hQ : Q=0
  · subst Q
    simpa using pow_pos hp.pos k
  · rw [hfactor, natDegree_mul (cyclotomic_ne_zero _ ℤ) hQ, cyclotomic_prime_power_degree p k hp] at hdeg
    have he : p^k*(p-1) + p^k = p^(k+1) := by
      rw [← Nat.mul_succ, Nat.sub_add_cancel hp.one_le, pow_succ]
    omega

theorem coeff_geom_shift_product (m p r j : ℕ) (hm : 0<m) (hr : r<m) (hj : j<p)
    (Q : ℤ[X]) (hQ : Q.natDegree < m) :
    ((∑ i ∈ Finset.range p, X^(m*i)) * Q).coeff (r+m*j) = Q.coeff r := by
  classical
  rw [Finset.sum_mul]
  simp only [finset_sum_coeff, coeff_X_pow_mul']
  rw [Finset.sum_eq_single j]
  · have hle : m*j ≤ r+m*j := by omega
    rw [if_pos hle]
    congr 1
    omega
  · intro i _ hne
    by_cases hlt : i<j
    · have hstep : m*i + m ≤ m*j := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hlt)
      rw [if_pos (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (hQ.trans_le (by omega))
    · have hi : j<i := lt_of_le_of_ne (Nat.le_of_not_gt hlt) (Ne.symm hne)
      have hstep : m*j+m ≤ m*i := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hi)
      rw [if_neg (by omega)]
  · intro h
    exact (h (Finset.mem_range.mpr hj)).elim

theorem coeff_cyclotomic_prime_power_mul (p k r j : ℕ) (hp : p.Prime)
    (hr : r<p^k) (hj : j<p) (Q : ℤ[X]) (hQ : Q.natDegree < p^k) :
    (cyclotomic (p^(k+1)) ℤ * Q).coeff (r+p^k*j) = Q.coeff r := by
  rw [cyclotomic_prime_pow_eq_geom_sum hp]
  simp only [← pow_mul]
  exact coeff_geom_shift_product (p^k) p r j (pow_pos hp.pos _) hr hj Q hQ

theorem primePower_eval_zero_coeff_periodic {K : Type*} [Field K] [CharZero K]
    {ζ : K} (p k : ℕ) (hp : p.Prime) (hζ : IsPrimitiveRoot ζ (p^(k+1)))
    (P : ℤ[X]) (hdeg : P.natDegree < p^(k+1)) (hzero : aeval ζ P=0) :
    ∀ r j : ℕ, r<p^k → j<p → P.coeff (r+p^k*j) = P.coeff r := by
  obtain ⟨Q,hfactor⟩ := (primitive_eval_zero_iff_cyclotomic_dvd hζ (pow_pos hp.pos _) P).1 hzero
  have hQ := cyclotomic_factor_degree_lt p k hp P Q hdeg hfactor
  intro r j hr hj
  rw [hfactor, coeff_cyclotomic_prime_power_mul p k r j hp hr hj Q hQ]
  have hzero := coeff_cyclotomic_prime_power_mul p k r 0 hp hr hp.pos Q hQ
  simpa using hzero.symm

def arrayPolynomial (m : ℕ) (f : Fin m → ℤ) : ℤ[X] :=
  ∑ i : Fin m, C (f i)*X^i.val

theorem arrayPolynomial_coeff {m : ℕ} (f : Fin m → ℤ) (i : Fin m) :
    (arrayPolynomial m f).coeff i.val = f i := by
  simp [arrayPolynomial, ← Fin.ext_iff]

theorem arrayPolynomial_natDegree_lt {m : ℕ} (hm : 0<m) (f : Fin m → ℤ) :
    (arrayPolynomial m f).natDegree < m := by
  unfold arrayPolynomial
  have he : (∑ i : Fin m, C (f i)*X^i.val).natDegree ≤ m-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact natDegree_C_mul_X_pow_le.trans (by omega)
  omega

end BurnsideRankTwo
