module

public import E160Upper.Quantization
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean identities used to exclude nested colour collisions

The first, second, and fourth vertices are at local times 0,1,3.
Consequently the second vertex is forced into a thinner shell. Equal
fine bins at the second and third vertices would put the first inside
the forbidden inner radius at that same centre.
-/

@[expose] public section

namespace E160Upper

open scoped BigOperators
open Real

noncomputable section

variable {n : ℕ}

abbrev euclid (v : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 v

theorem euclid_dist_sq (v w : Fin n → ℝ) :
    dist (euclid v) (euclid w)^2 = ∑ i, (v i-w i)^2 := by
  simp [EuclideanSpace.dist_sq_eq, Real.dist_eq, sq_abs]

theorem euclid_dist (v w : Fin n → ℝ) :
    dist (euclid v) (euclid w) = √(∑ i, (v i-w i)^2) := by
  rw [← euclid_dist_sq, sqrt_sq dist_nonneg]

theorem outer_gap (a w h : Fin n → ℝ) (hw : ∀ i, w i = a i+3*h i)
    {C : ℝ} (hC : ∑ i, (h i)^2 ≤ C) :
    dist (euclid a) (euclid w) ≤ 3*√C := by
  rw [euclid_dist]
  have hn : (∑ i, (a i - w i) ^ 2) = 9*(∑ i, (h i)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hw]
    ring
  rw [hn, sqrt_mul (by norm_num : (0:ℝ)≤9)]
  rw [show √(9:ℝ) = 3 by rw [show (9:ℝ)=3^2 by norm_num,sqrt_sq (by norm_num : (0:ℝ)≤3)]]
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt hC) (by norm_num)

theorem chord_identity (a b w v h : Fin n → ℝ)
    (hb : ∀ i, b i = a i+h i) (hw : ∀ i, w i = a i+3*h i) :
    dist (euclid b) (euclid v)^2 + 2*(∑ i, (h i)^2) =
      (2*dist (euclid a) (euclid v)^2 + dist (euclid w) (euclid v)^2)/3 := by
  simp only [euclid_dist_sq]
  rw [div_eq_mul_inv, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [hb,hw]
  ring

theorem inner_distance (a b w v h : Fin n → ℝ)
    (hb : ∀ i, b i = a i+h i) (hw : ∀ i, w i = a i+3*h i)
    (haC : dist (euclid a) (euclid v) ≤ √(n:ℝ))
    (hwC : dist (euclid w) (euclid v) ≤ √(n:ℝ))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1) (hlarge : δ*n ≤ ∑ i, (h i)^2) :
    dist (euclid b) (euclid v) ≤ √((1-δ)*n) := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hpos : 0 ≤ (1-δ)*(n:ℝ) := mul_nonneg (sub_nonneg.mpr hδ) hn
  have ha := pow_le_pow_left₀ dist_nonneg haC 2
  have hw' := pow_le_pow_left₀ dist_nonneg hwC 2
  rw [sq_sqrt hn] at ha hw'
  have he := chord_identity a b w v h hb hw
  apply (le_sqrt (by positivity) hpos).mpr
  nlinarith [mul_nonneg hδ0 hn]

theorem fine_proximity (a b c : Fin n → ℝ) {W Wmin δ η : ℝ}
    (hδ : 0 < δ) (hWmin : 0 < Wmin) (hW : Wmin ≤ W)
    (heq : ∀ i, a i-b i=b i-c i)
    (hη : η = δ*Wmin/48)
    (hbin : ∀ i, ⌊b i/η⌋=⌊c i/η⌋) :
    dist (euclid (fun i => a i/W)) (euclid (fun i => b i/W)) ≤ (δ/48) * √(n:ℝ) := by
  have hp := quantized_block_bound a b c hWmin hW (hη ▸ (by positivity)) hbin heq
  rw [euclid_dist]
  simp_rw [← sub_div]
  refine hp.trans_eq ?_
  congr 1
  rw [hη]
  field_simp

theorem near_shell_impossible {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hn : 0 < n)
    (a b c : EuclideanSpace ℝ (Fin n))
    (hab : dist a b ≤ δ/48*√(n:ℝ))
    (hbc : dist b c ≤ √((1-δ)*(n:ℝ))) :
    dist a c < √((1-δ/2)*(n:ℝ)) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n:ℝ) := sqrt_pos.2 hp
  have ha : 0 ≤ 1-δ := by linarith
  have hb : 0 ≤ 1-δ/2 := by linarith
  rw [sqrt_mul ha] at hbc
  rw [sqrt_mul hb]
  calc
    _ ≤ dist a b + dist b c := dist_triangle _ _ _
    _ ≤ (√(1-δ)+δ/16)*√(n:ℝ) := by
      have hh := mul_le_mul_of_nonneg_right (show δ/48≤δ/16 by linarith) hs.le
      linarith only [hab,hbc,hh,add_mul (√(1-δ)) (δ/16) (√(n:ℝ))]
    _ < _ := mul_lt_mul_of_pos_right (shell_gap hδ hδ') hs

end
end E160Upper

#print axioms E160Upper.chord_identity
#print axioms E160Upper.near_shell_impossible
