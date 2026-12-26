module

public import Mathlib

@[expose] public section

namespace BurnsideRankTwo

open Polynomial
open scoped BigOperators Polynomial

theorem primitive_eval_zero_iff_cyclotomic_dvd {K : Type*} [Field K] [CharZero K]
    {ζ : K} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (P : ℤ[X]) :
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
      have h : (p-1).succ = p := Nat.sub_add_cancel hp.one_le
      rw [← Nat.mul_succ, h, pow_succ]
    omega

theorem coeff_geom_shift_product (m p r j : ℕ) (hm : 0 < m) (hr : r < m) (hj : j < p)
    (Q : ℤ[X]) (hQ : Q.natDegree < m) :
    ((∑ i ∈ Finset.range p, X^(m*i)) * Q).coeff (r+m*j) = Q.coeff r := by
  classical
  rw [Finset.sum_mul]
  change (Polynomial.lcoeff ℤ (r+m*j)) (∑ i ∈ Finset.range p, X^(m*i)*Q) = Q.coeff r
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_X_pow_mul']
  rw [Finset.sum_eq_single j]
  · have hle : m*j ≤ r+m*j := by omega
    rw [if_pos hle]
    congr 1
    omega
  · intro i _ hne
    by_cases hlt : i < j
    · have hstep : m*i + m ≤ m*j := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hlt)
      rw [if_pos (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (hQ.trans_le (by omega))
    · have hi : j < i := lt_of_le_of_ne (Nat.le_of_not_gt hlt) (Ne.symm hne)
      have hstep : m*j+m ≤ m*i := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hi)
      rw [if_neg (by omega)]
  · intro h
    exact (h (Finset.mem_range.mpr hj)).elim

theorem coeff_cyclotomic_prime_power_mul (p k r j : ℕ) (hp : p.Prime)
    (hr : r < p^k) (hj : j < p) (Q : ℤ[X]) (hQ : Q.natDegree < p^k) :
    (cyclotomic (p^(k+1)) ℤ * Q).coeff (r+p^k*j) = Q.coeff r := by
  rw [cyclotomic_prime_pow_eq_geom_sum hp]
  simp only [← pow_mul]
  exact coeff_geom_shift_product (p^k) p r j (pow_pos hp.pos _) hr hj Q hQ

theorem primePower_eval_zero_coeff_periodic {K : Type*} [Field K] [CharZero K]
    {ζ : K} (p k : ℕ) (hp : p.Prime) (hζ : IsPrimitiveRoot ζ (p^(k+1)))
    (P : ℤ[X]) (hdeg : P.natDegree < p^(k+1)) (hzero : aeval ζ P=0) :
    ∀ r j : ℕ, r < p^k → j < p → P.coeff (r+p^k*j) = P.coeff r := by
  obtain ⟨Q,hfactor⟩ := (primitive_eval_zero_iff_cyclotomic_dvd hζ (pow_pos hp.pos _) P).1 hzero
  have hQ := cyclotomic_factor_degree_lt p k hp P Q hdeg hfactor
  intro r j hr hj
  rw [hfactor, coeff_cyclotomic_prime_power_mul p k r j hp hr hj Q hQ]
  have hzero := coeff_cyclotomic_prime_power_mul p k r 0 hp hr hp.pos Q hQ
  simpa using hzero.symm

noncomputable def arrayPolynomial (m : ℕ) (f : Fin m → ℤ) : ℤ[X] :=
  ∑ i : Fin m, C (f i)*X^i.val

theorem arrayPolynomial_coeff {m : ℕ} (f : Fin m → ℤ) (i : Fin m) :
    (arrayPolynomial m f).coeff i.val = f i := by
  simp [arrayPolynomial, ← Fin.ext_iff]

theorem arrayPolynomial_natDegree_lt {m : ℕ} (hm : 0 < m) (f : Fin m → ℤ) :
    (arrayPolynomial m f).natDegree < m := by
  unfold arrayPolynomial
  have he : (∑ i : Fin m, C (f i)*X^i.val).natDegree ≤ m-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    have he := (natDegree_mul_le (p := (C (f i) : ℤ[X])) (q := X^i.val))
    simp only [natDegree_C,natDegree_X_pow,zero_add] at he
    exact he.trans (by have hi := i.isLt; omega)
  omega

theorem primePower_coeff_periodic_eval_zero {K : Type*} [Field K] [CharZero K]
    {ζ : K} (p k : ℕ) (hp : p.Prime) (hζ : IsPrimitiveRoot ζ (p^(k+1)))
    (P : ℤ[X]) (hdeg : P.natDegree < p^(k+1))
    (hper : ∀ r j, r < p^k → j < p → P.coeff (r+p^k*j) = P.coeff r) :
    aeval ζ P = 0 := by
  let Q := arrayPolynomial (p^k) (fun i => P.coeff i.val)
  have hQ : Q.natDegree < p^k := arrayPolynomial_natDegree_lt (pow_pos hp.pos _) _
  have hQcoeff (r : ℕ) (hr : r < p^k) : Q.coeff r = P.coeff r :=
    arrayPolynomial_coeff _ ⟨r,hr⟩
  have he : P = cyclotomic (p^(k+1)) ℤ * Q := by
    ext t
    by_cases ht : t < p^(k+1)
    · let r := t % p^k
      let j := t / p^k
      have hr : r < p^k := Nat.mod_lt _ (pow_pos hp.pos _)
      have hj : j < p := (Nat.div_lt_iff_lt_mul (pow_pos hp.pos k)).2 (by simpa [pow_succ,mul_comm] using ht)
      have hdecomp : r+p^k*j=t := Nat.mod_add_div t _
      rw [← hdecomp, hper r j hr hj, coeff_cyclotomic_prime_power_mul p k r j hp hr hj Q hQ,
        hQcoeff r hr]
    · have hprod : (cyclotomic (p^(k+1)) ℤ * Q).natDegree < p^(k+1) := by
        apply lt_of_le_of_lt natDegree_mul_le
        rw [cyclotomic_prime_power_degree p k hp]
        have he : p^k*(p-1)+p^k = p^(k+1) := by
          have h : (p-1).succ = p := Nat.sub_add_cancel hp.one_le
          rw [← Nat.mul_succ, h, pow_succ]
        omega
      exact (coeff_eq_zero_of_natDegree_lt (hdeg.trans_le (Nat.le_of_not_gt ht))).trans
        (coeff_eq_zero_of_natDegree_lt (hprod.trans_le (Nat.le_of_not_gt ht))).symm
  exact (primitive_eval_zero_iff_cyclotomic_dvd hζ (pow_pos hp.pos _) P).2 ⟨Q,he⟩

noncomputable def cyclicPoly (n : ℕ) (f : ZMod n → ℤ) : ℤ[X] :=
  arrayPolynomial n fun i => f i.val

theorem cyclicPoly_coeff (n : ℕ) (f : ZMod n → ℤ) (i : ℕ) (hi : i < n) :
    (cyclicPoly n f).coeff i = f (i : ZMod n) :=
  arrayPolynomial_coeff _ ⟨i,hi⟩

theorem cyclic_poly_eval_iff_blocks {K : Type*} [Field K] [CharZero K]
    {ζ : K} (p k : ℕ) (hp : p.Prime) (hζ : IsPrimitiveRoot ζ (p^(k+1)))
    (f : ZMod (p^(k+1)) → ℤ) :
    aeval ζ (cyclicPoly (p^(k+1)) f) = 0 ↔
      ∀ r j : ℕ, r < p^k → j < p → f ((r+p^k*j : ℕ) : ZMod (p^(k+1))) = f (r : ZMod (p^(k+1))) := by
  have hdeg : (cyclicPoly (p^(k+1)) f).natDegree < p^(k+1) :=
    arrayPolynomial_natDegree_lt (pow_pos hp.pos _) _
  have hbounds (r j : ℕ) (hr:r < p^k) (hj:j < p) :
      r+p^k*j < p^(k+1) := by
    rw [pow_succ]
    have h := Nat.mul_le_mul_left (p^k) (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at h
    omega
  constructor
  · intro h r j hr hj
    have e := primePower_eval_zero_coeff_periodic p k hp hζ _ hdeg h r j hr hj
    rw [cyclicPoly_coeff _ _ _ (hbounds r j hr hj),
      cyclicPoly_coeff _ _ _ (show r < p^(k+1) from by simpa using hbounds r 0 hr hp.pos)] at e
    exact e
  · intro h
    apply primePower_coeff_periodic_eval_zero p k hp hζ _ hdeg
    intro r j hr hj
    rw [cyclicPoly_coeff _ _ _ (hbounds r j hr hj)]
    have hr' : r < p^(k+1) := by simpa using hbounds r 0 hr hp.pos
    rw [cyclicPoly_coeff _ _ _ hr']
    exact h r j hr hj

theorem blocks_iff_cyclic_period (p k : ℕ) (hp : p.Prime)
    (f : ZMod (p^(k+1)) → ℤ) :
    (∀ r j : ℕ, r < p^k → j < p → f ((r+p^k*j : ℕ) : ZMod (p^(k+1))) = f (r : ZMod (p^(k+1)))) ↔
      ∀ x : ZMod (p^(k+1)), f (x + (p^k : ℕ)) = f x := by
  letI : NeZero (p^(k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  constructor
  · intro h x
    let r := x.val % p^k
    let j := x.val / p^k
    have hr : r < p^k := Nat.mod_lt _ (pow_pos hp.pos _)
    have hj : j < p := (Nat.div_lt_iff_lt_mul (pow_pos hp.pos k)).2
      (by simpa [pow_succ,mul_comm] using ZMod.val_lt x)
    have hx : ((r+p^k*j : ℕ) : ZMod (p^(k+1))) = x := by
      rw [Nat.mod_add_div,ZMod.natCast_zmod_val]
    have hnext : x + ((p^k : ℕ) : ZMod (p^(k+1))) = ((r+p^k*(j+1) : ℕ) : ZMod (p^(k+1))) := by
      rw [← hx, Nat.mul_succ]
      push_cast
      ring
    rw [hnext]
    by_cases hj' : j+1 < p
    · rw [h r (j+1) hr hj', ← hx, h r j hr hj]
    · have he : j+1=p := by omega
      rw [he, ← pow_succ,Nat.cast_add,ZMod.natCast_self,add_zero,← hx,h r j hr hj]
  · intro h r j hr hj
    have iterate : ∀ a : ℕ, f ((r+p^k*a : ℕ) : ZMod (p^(k+1))) = f (r : ZMod (p^(k+1))) := by
      intro a
      induction a with
      | zero => simp
      | succ a ih =>
        rw [Nat.mul_succ, ← add_assoc, Nat.cast_add,h,ih]
    exact iterate j

theorem cyclic_poly_eval_iff_period {K : Type*} [Field K] [CharZero K]
    {ζ : K} (p k : ℕ) (hp : p.Prime) (hζ : IsPrimitiveRoot ζ (p^(k+1)))
    (f : ZMod (p^(k+1)) → ℤ) :
    aeval ζ (cyclicPoly (p^(k+1)) f) = 0 ↔
      ∀ x : ZMod (p^(k+1)), f (x + (p^k : ℕ)) = f x := by
  rw [cyclic_poly_eval_iff_blocks p k hp hζ, blocks_iff_cyclic_period p k hp]

#print axioms cyclic_poly_eval_iff_period

end BurnsideRankTwo
