module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-!
# A finite geometric menu of scales

The mesh is 4^i/D, and the index runs from zero to 5k inclusive.
Its two endpoints suffice for the advertised energy sandwich.
-/

@[expose] public section

namespace E160Upper.Mixing

private theorem scale_index (n : ℕ) {T : ℝ} (hT : 1 ≤ T) (hcap : T ≤ ((4:ℝ)^n)^2) :
    ∃ i : Fin (n+1), ((4:ℝ)^i.val)^2 ≤ T ∧ T ≤ 16*((4:ℝ)^i.val)^2 := by
  classical
  let P (i : ℕ) := ((4:ℝ)^i)^2 ≤ T
  have hp : P 0 := by simpa [P] using hT
  let i := Nat.findGreatest P n
  have hi : P i := Nat.findGreatest_spec (Nat.zero_le n) hp
  have hin : i ≤ n := Nat.findGreatest_le n
  refine ⟨⟨i,Nat.lt_succ_of_le hin⟩,hi,?_⟩
  change T ≤ 16*((4:ℝ)^i)^2
  rcases hin.eq_or_lt with he | hl
  · rw [he]
    exact hcap.trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
  · have hg : ¬P (i+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self i) hl
    have hu := lt_of_not_ge hg
    rw [pow_succ (4:ℝ) i,mul_pow] at hu
    linarith only [hu]


/-- Choose a scale from a single menu for all energies in the range.
The radius 4^w / D is positive and never below 1/D. -/
theorem scale_select {D k q : ℕ} (hD : 1 ≤ D) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (hcap : D^2*k*q ≤ 4^(5*k)) (S : ℝ) (h₁ : 1 ≤ S) (h₂ : S ≤ D * (q:ℝ)^2) :
    ∃ w : Fin (5*k+1), (1/(k:ℝ)^2)*D ≤ S / ((4:ℝ)^w.val / D)^2 ∧
      S / ((4:ℝ)^w.val / D)^2 ≤ 16*(1/(k:ℝ)^2)*D := by
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hK : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hQ : (1:ℝ) ≤ q := by exact_mod_cast hq
  have h₀ : 1 ≤ S * (k:ℝ)^2 * D :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₁ (one_le_pow₀ hK)) hd
  have hcap' : (D:ℝ)^2 * k * q ≤ (4:ℝ)^(5*k) := by exact_mod_cast hcap
  have hd' : (D:ℝ) ≤ (D:ℝ)^2 := by nlinarith
  have hu : S * (k:ℝ)^2 * D ≤ ((4:ℝ)^(5*k))^2 := by
    calc
      _ ≤ ((D:ℝ) * (q:ℝ)^2) * (k:ℝ)^2 * D := by gcongr
      _ = ((D:ℝ)*k*q)^2 := by ring
      _ ≤ ((D:ℝ)^2*k*q)^2 := by gcongr
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hcap' _
  obtain ⟨w,hl,hr⟩ := scale_index (5*k) h₀ hu
  have dk : (0:ℝ) < k := zero_lt_one.trans_le hK
  have dd : (0:ℝ) < D := zero_lt_one.trans_le hd
  refine ⟨w,?_,?_⟩
  · field_simp
    linarith only [hl]
  · field_simp
    linarith only [hr]

end E160Upper.Mixing
