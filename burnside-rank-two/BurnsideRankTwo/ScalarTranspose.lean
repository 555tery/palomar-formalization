module

public import Mathlib

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators Matrix

theorem transposeIndexSquare {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F J U V : Matrix ι ι ℤ) (n : ℕ)
    (hFJ : F * J = (n : ℤ) • (1 : Matrix ι ι ℤ))
    (hJV : J * V = U * Fᵀ) :
    J.det.natAbs^2 * V.det.natAbs =
      n^Fintype.card ι * U.det.natAbs := by
  have hf : F.det.natAbs * J.det.natAbs = n^Fintype.card ι := by
    have hh := congrArg (fun M : Matrix ι ι ℤ => M.det.natAbs) hFJ
    change (F * J).det.natAbs = (((n : ℤ) • (1 : Matrix ι ι ℤ))).det.natAbs at hh
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, Int.natAbs_mul,
      Int.natAbs_pow] at hh
    simpa using hh
  have hj : J.det.natAbs * V.det.natAbs = U.det.natAbs * F.det.natAbs := by
    have hh := congrArg (fun M : Matrix ι ι ℤ => M.det.natAbs) hJV
    simpa [Matrix.det_mul, Matrix.det_transpose, Int.natAbs_mul] using hh
  calc
    _ = J.det.natAbs * (J.det.natAbs * V.det.natAbs) := by ring
    _ = U.det.natAbs * (F.det.natAbs * J.det.natAbs) := by rw [hj]; ring
    _ = _ := by rw [hf, mul_comm]

theorem pPower_from_square (p x a b : ℕ) (hp : p.Prime)
    (h : x^2 * p^b = p^a) :
    ∃ e : ℕ, x = p^e ∧ 2*e+b = a := by
  have hd : x ∣ p^a := ⟨x*p^b, by rw [← h]; ring⟩
  obtain ⟨e,_,he⟩ := (Nat.dvd_prime_pow hp).mp hd
  refine ⟨e,he,?_⟩
  rw [he, ← pow_mul, ← pow_add] at h
  have hh := Nat.pow_right_injective hp.two_le h
  omega

theorem scalarIndex_via_transposes {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F J U V : Matrix ι ι ℤ) (p k a b : ℕ) (hp : p.Prime)
    (hFJ : F * J = ((p^k : ℕ) : ℤ) • (1 : Matrix ι ι ℤ))
    (hJV : J * V = U * Fᵀ)
    (hU : U.det.natAbs = p^a) (hV : V.det.natAbs = p^b) :
    ∃ e : ℕ, J.det.natAbs = p^e ∧
      2*e+b = k*Fintype.card ι + a := by
  have h := transposeIndexSquare F J U V (p^k) hFJ hJV
  rw [hU,hV,←pow_mul,←pow_add] at h
  exact pPower_from_square p J.det.natAbs _ _ hp h

end BurnsideRankTwo
