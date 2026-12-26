module

import Mathlib.Data.Rat.Basic
import Mathlib.Tactic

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

end BurnsideRankTwo
