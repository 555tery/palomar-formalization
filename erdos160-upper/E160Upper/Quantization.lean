module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

/-!
# Coordinate rounding in the fine palette

Equal coordinate bins bound the Euclidean displacement on a sampled block.
The estimates apply in a transformed coordinate system without any
orthogonality assumption on the transformation.
-/

@[expose] public section

namespace E160Upper

open scoped BigOperators
open Real

theorem floor_same_abs_sub {a b η : ℝ} (hη : 0 < η) (h : ⌊a/η⌋ = ⌊b/η⌋) :
    |a-b| < η := by
  have ha := Int.floor_le (a/η)
  have ha' := Int.lt_floor_add_one (a/η)
  have hb := Int.floor_le (b/η)
  have hb' := Int.lt_floor_add_one (b/η)
  rw [h] at ha ha'
  apply abs_lt.mpr
  constructor
  · have hh : b/η - a/η < 1 := by linarith
    rw [← sub_div, div_lt_one hη] at hh
    linarith
  · have hh : a/η - b/η < 1 := by linarith
    rwa [← sub_div, div_lt_one hη] at hh

theorem scaled_displacement {b c a W Wmin η : ℝ}
    (hWmin : 0 < Wmin) (hW : Wmin ≤ W) (hη : 0 < η)
    (h : ⌊b/η⌋=⌊c/η⌋) (heq : a-b = b-c) :
    |(a-b)/W| ≤ η/Wmin := by
  have pW : 0 < W := hWmin.trans_le hW
  rw [abs_div, abs_of_nonneg pW.le, heq]
  exact ((div_le_div_of_nonneg_right (floor_same_abs_sub hη h).le pW.le).trans
    (div_le_div_of_nonneg_left hη.le hWmin hW))

theorem quantized_block_bound {n : ℕ} (a b c : Fin n → ℝ)
    {W Wmin η : ℝ} (hWmin : 0 < Wmin) (hW : Wmin ≤ W) (hη : 0 < η)
    (h : ∀ i, ⌊b i/η⌋=⌊c i/η⌋) (heq : ∀ i, a i-b i=b i-c i) :
    √(∑ i, ((a i-b i)/W)^2) ≤ (η/Wmin) * √(n:ℝ) := by
  have hs : ∑ i, ((a i-b i)/W)^2 ≤ (n:ℝ)*(η/Wmin)^2 := by
    conv_rhs => rw [← Fintype.card_fin n, ← Finset.card_univ (α := Fin n)]
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i _
    have hi := scaled_displacement hWmin hW hη (h i) (heq i)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hi _
  calc
    _ ≤ √((n:ℝ)*(η/Wmin)^2) := sqrt_le_sqrt hs
    _ = _ := by
      rw [sqrt_mul (Nat.cast_nonneg _), sqrt_sq (by positivity), mul_comm]

/-- Difference of squared-distance shells at separation δ is much larger
than the rounding error δ/16 (with radii normalized by √n). -/
theorem shell_gap {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) :
    √(1-δ) + δ/16 < √(1-δ/2) := by
  have h10 : 0 ≤ 1-δ := by linarith
  have h11 : 0 ≤ 1-δ/2 := by linarith
  have hA := sq_sqrt h10
  have hB := sq_sqrt h11
  have hA1 : √(1-δ) ≤ 1 := by
    simpa only [sqrt_one] using sqrt_le_sqrt (show 1-δ ≤ 1 by linarith)
  have hB1 : √(1-δ/2) ≤ 1 := by
    simpa only [sqrt_one] using sqrt_le_sqrt (show 1-δ/2 ≤ 1 by linarith)
  have hf : (√(1-δ/2) - √(1-δ)) * (√(1-δ/2) + √(1-δ)) = δ/2 := by nlinarith
  have hsum : 0 ≤ √(1-δ/2) + √(1-δ) := by positivity
  by_contra! h
  have hmul := mul_le_mul_of_nonneg_right (show √(1-δ/2) - √(1-δ) ≤ δ/16 by linarith) hsum
  nlinarith [mul_le_mul_of_nonneg_left (show √(1-δ/2) + √(1-δ) ≤ 2 by linarith) (show 0 ≤ δ/16 by positivity)]

end E160Upper

#print axioms E160Upper.quantized_block_bound
#print axioms E160Upper.shell_gap
