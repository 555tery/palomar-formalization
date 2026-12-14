module

public import E160Upper.Centres
public import E160Upper.CentreBounds
public import E160Upper.LocalLabels
public import E160Upper.BudgetParameters
public import E160Upper.DigitPalette
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Instantiate the shell lemma on the finite digit grid

The probability lemma is invoked for each scale independently. Its
uniform hypotheses only depend on grid size and the dimensions. The
common list from LocalLabels is then valid across all scales of a system.
-/

@[expose] public section

namespace E160Upper

open scoped BigOperators
open Real

theorem dyadic_parameter_bounds {j k q m n D : ℕ} (hj : 10 ≤ j)
    (hk : k = 2^j) (hq : q = 1+6*4^k) (hm : m = k*j)
    (hn : n = 10^8*k^2) (hD : D = m*n) :
    1024 ≤ k ∧ Odd q ∧ 4*(k:ℝ) ≤ m ∧ (m:ℝ) ≤ D ∧
      (D:ℝ) ≤ 10^8*(k:ℝ)^4 ∧ q ≤ 7*4^k ∧ 4^k ≤ q ∧
      (n:ℝ) = 10^8*(k:ℝ)^2 ∧ 1024 ≤ n ∧ 1 ≤ D ∧ 1 ≤ m := by
  have hk0 : 1024 ≤ k := by
    rw [hk, show 1024 = (2:ℕ)^10 by norm_num]
    exact Nat.pow_le_pow_right (by norm_num) hj
  have hqodd : Odd q := by
    refine ⟨3*4^k,?_⟩
    rw [hq]
    omega
  have hq7 : q ≤ 7*4^k := by
    have hh : 0 < (4:ℕ)^k := by positivity
    rw [hq]
    omega
  have hlq : 4^k ≤ q := by rw [hq]; omega
  have h44 : 4*k ≤ m := by
    rw [hm, mul_comm 4]
    exact Nat.mul_le_mul_left _ (by omega)
  have hn0 : 1024 ≤ n := by
    rw [hn]
    have hh := Nat.pow_le_pow_left (show 1≤k by omega) 2
    have h := Nat.mul_le_mul_left (10^8) hh
    exact (by norm_num : 1024≤10^8*1^2) |>.trans h
  have hmD : m ≤ D := by
    rw [hD]
    exact Nat.le_mul_of_pos_right _ (by omega : 0<n)
  have hm1 : 1 ≤ m := by omega
  have hjk : j ≤ k := by
    rw [hk]
    have hh := dyadic_lower hj
    omega
  have hm2 : m ≤ k^2 := by rw [hm, pow_two]; exact Nat.mul_le_mul_left _ hjk
  have hD' : D ≤ 10^8 * k^4 := by
    rw [hD, hn]
    calc
      _ ≤ k^2*(10^8*k^2) := Nat.mul_le_mul_right _ hm2
      _ = _ := by ring
  exact ⟨hk0,hqodd,by exact_mod_cast h44,by exact_mod_cast hmD,by exact_mod_cast hD',
    hq7,hlq,by exact_mod_cast hn,hn0,by omega,hm1⟩

theorem labels_at_scale {j k q m n D : ℕ} (hj : 10 ≤ j)
    (hk : k = 2^j) (hq : q = 1+6*4^k) (hm : m = k*j)
    (hn : n = 10^8*k^2) (hD : D = m*n)
    (u : Fin (5*k+1) → (Fin D → Fin q) → Fin m → EuclideanSpace ℝ (Fin n)) :
    let δ : ℝ := (1/10000) * (1/(k:ℝ)^2)
    let C : ℝ := 512*(1/(k:ℝ)^2)*(n:ℝ)
    Nonempty (LocalLabels u √((1-δ)*n) √((1-δ/2)*n) √(n:ℝ)
      (√(n:ℝ)+3*√C) (4^m) (hashCount k D) (2^(10^11*k)) (listLen j)) := by
  obtain ⟨hk0,hqodd,hm4,hmD,hD4,hq7,hlq,hnr,hn1024,hD1,hm1⟩ :=
    dyadic_parameter_bounds hj hk hq hm hn hD
  have hD' : D = k*j*(10^8*k^2) := by rw [hD,hm,hn]
  have hT : 1 ≤ k*D := Nat.mul_pos (by omega) (by omega)
  have hX : Fintype.card (Fin D → Fin q) = q^D := by simp
  have hE := centre_global_error hk0 hm4 hmD hD4 hq7
  have hl : exp (m:ℝ) ≤ ((4^m:ℕ):ℝ) := by exact_mod_cast (family_exp_bounds m).1
  have hl' : ((4^m:ℕ):ℝ) ≤ exp (2*m) := by exact_mod_cast (family_exp_bounds m).2
  obtain ⟨_,_,hd,hri,hir,hrR,hsmall,hlarge⟩ :=
    centre_radius_parameters (by omega : 1 ≤ k) hnr
  have hℓ := hitting_cost hj hk hD'
  push_cast at hℓ
  apply nonempty_local_labels (J:=k*D) u (by omega) (by positivity)
    (by simpa only [hX] using hash_cost hq7) (by simpa using hℓ)
  intro s
  exact Centres.exists_centres (u s) finrank_euclideanSpace_fin hd hri hir hrR hsmall
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hlarge) hm1 hT hl hl'
    (by simpa only [hX, Nat.cast_pow, Nat.cast_ofNat] using hE)

end E160Upper

#print axioms E160Upper.labels_at_scale
