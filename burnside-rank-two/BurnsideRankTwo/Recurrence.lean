module

public import Mathlib

@[expose] public section

namespace BurnsideRankTwo

def scalarLength (p k n : ℚ) : ℚ :=
  k * n ^ 2 / 2 - n * (n - 1) / (2 * (p - 1))

def powerCorrection (p k n : ℚ) : ℚ :=
  p * (n - 1) / (p - 1) - k

def primitiveLength (p k m : ℚ) : ℚ :=
  (k * (p ^ 2 - 1) - (p - 1)) * m ^ 2 / 2

def fullLength (p k n : ℚ) : ℚ :=
  2 * k + scalarLength p k n - powerCorrection p k n

theorem scalar_zero (p : ℚ) : scalarLength p 0 1 = 0 := by
  simp [scalarLength]

theorem correction_zero (p : ℚ) : powerCorrection p 0 1 = 0 := by
  simp [powerCorrection]

theorem scalar_one (p : ℚ) (hp : p ≠ 1) :
    scalarLength p 1 p = p * (p - 1) / 2 := by
  unfold scalarLength
  field_simp [sub_ne_zero.mpr hp]
  <;> ring

theorem correction_one (p : ℚ) (hp : p ≠ 1) :
    powerCorrection p 1 p = p - 1 := by
  unfold powerCorrection
  field_simp [sub_ne_zero.mpr hp]
  <;> ring

theorem scalar_two_step (p k n : ℚ) (hp : p ≠ 1) :
    scalarLength p (k + 2) (p ^ 2 * n) =
      p ^ 2 * scalarLength p k n + primitiveLength p (k + 2) (p * n) := by
  unfold scalarLength primitiveLength
  field_simp [sub_ne_zero.mpr hp]
  <;> ring

theorem correction_two_step (p k n : ℚ) (hp : p ≠ 1) :
    powerCorrection p (k + 2) (p ^ 2 * n) =
      powerCorrection p k n + (p + 1) * p * n - 2 := by
  unfold powerCorrection
  field_simp [sub_ne_zero.mpr hp]
  <;> ring

theorem full_length_formula (p k n : ℚ) (hp : p ≠ 1) :
    fullLength p k n =
      k * n ^ 2 / 2 - (n - 1) * (n + 2 * p) / (2 * (p - 1)) + 3 * k := by
  unfold fullLength scalarLength powerCorrection
  field_simp [sub_ne_zero.mpr hp]
  <;> ring

theorem scalar_unique (p : ℚ) (hp : p ≠ 1) (a : ℕ → ℚ)
    (h0 : a 0 = 0) (h1 : a 1 = p * (p - 1) / 2)
    (hstep : ∀ k : ℕ, a (k + 2) =
      p ^ 2 * a k + primitiveLength p ((k + 2 : ℕ) : ℚ) (p ^ (k + 1))) :
    ∀ k : ℕ, a k = scalarLength p (k : ℚ) (p ^ k) := by
  have hpair : ∀ k : ℕ,
      a k = scalarLength p (k : ℚ) (p ^ k) ∧
      a (k + 1) = scalarLength p ((k + 1 : ℕ) : ℚ) (p ^ (k + 1)) := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using h0.trans (scalar_zero p).symm
      · simpa using h1.trans (scalar_one p hp).symm
    | succ k ih =>
      constructor
      · exact ih.2
      · change a (k + 2) = scalarLength p ((k + 2 : ℕ) : ℚ) (p ^ (k + 2))
        rw [hstep, ih.1]
        simpa [pow_add, mul_comm] using (scalar_two_step p (k : ℚ) (p ^ k) hp).symm
  intro k
  exact (hpair k).1

theorem correction_unique (p : ℚ) (hp : p ≠ 1) (w : ℕ → ℚ)
    (h0 : w 0 = 0) (h1 : w 1 = p - 1)
    (hstep : ∀ k : ℕ, w (k + 2) = w k + (p + 1) * p ^ (k + 1) - 2) :
    ∀ k : ℕ, w k = powerCorrection p (k : ℚ) (p ^ k) := by
  have hpair : ∀ k : ℕ,
      w k = powerCorrection p (k : ℚ) (p ^ k) ∧
      w (k + 1) = powerCorrection p ((k + 1 : ℕ) : ℚ) (p ^ (k + 1)) := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using h0.trans (correction_zero p).symm
      · simpa using h1.trans (correction_one p hp).symm
    | succ k ih =>
      constructor
      · exact ih.2
      · change w (k + 2) = powerCorrection p ((k + 2 : ℕ) : ℚ) (p ^ (k + 2))
        rw [hstep, ih.1]
        simpa [pow_add, mul_comm, mul_left_comm, mul_assoc] using
          (correction_two_step p (k : ℚ) (p ^ k) hp).symm
  intro k
  exact (hpair k).1

theorem order_exponent_of_recurrences (p : ℚ) (hp : p ≠ 1) (a w : ℕ → ℚ)
    (a0 : a 0 = 0) (a1 : a 1 = p * (p - 1) / 2)
    (astep : ∀ k : ℕ, a (k + 2) =
      p ^ 2 * a k + primitiveLength p ((k + 2 : ℕ) : ℚ) (p ^ (k + 1)))
    (w0 : w 0 = 0) (w1 : w 1 = p - 1)
    (wstep : ∀ k : ℕ, w (k + 2) = w k + (p + 1) * p ^ (k + 1) - 2)
    (k : ℕ) :
    2 * (k : ℚ) + a k - w k =
      (k : ℚ) * (p ^ k) ^ 2 / 2 -
      (p ^ k - 1) * (p ^ k + 2 * p) / (2 * (p - 1)) + 3 * (k : ℚ) := by
  rw [scalar_unique p hp a a0 a1 astep k, correction_unique p hp w w0 w1 wstep k]
  exact full_length_formula p (k : ℚ) (p ^ k) hp

end BurnsideRankTwo
