module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

/-!
# Palette of the finite thin-shell construction

The coarse component for each system and scale records a family and the
per-block hash identifiers. The fine component records one block list per
system, with its coordinate bins. This file only counts these colours.
-/

@[expose] public section

namespace E160Upper

open Real

/-- Systems S, scales T, blocks M of size n, L families, F hash indices,
B hash values, ℓ entries in the fine list, and Q coordinate bins. -/
abbrev Palette (S T M n L F B ℓ Q : ℕ) :=
  Fin S → ((Fin T → (Fin L × (Fin M → Fin F × Fin B))) ×
             (Fin ℓ → (Fin M × (Fin n → Fin Q))))

theorem palette_card (S T M n L F B ℓ Q : ℕ) :
    Fintype.card (Palette S T M n L F B ℓ Q) =
       ((L * (F * B)^M)^T * (M * Q^n)^ℓ)^S := by
  simp [Palette, Fintype.card_prod]

theorem palette_log (S T M n L F B ℓ Q : ℕ)
    (hM : 0 < M) (hL : 0 < L) (hF : 0 < F) (hB : 0 < B) (hQ : 0 < Q) :
    log (Fintype.card (Palette S T M n L F B ℓ Q) : ℝ) =
      (S : ℝ) * ((T : ℝ) * (log L + M * (log F + log B)) +
        (ℓ : ℝ) * (log M + n * log Q)) := by
  have pM : (0:ℝ) < M := by exact_mod_cast hM
  have pL : (0:ℝ) < L := by exact_mod_cast hL
  have pF : (0:ℝ) < F := by exact_mod_cast hF
  have pB : (0:ℝ) < B := by exact_mod_cast hB
  have pQ : (0:ℝ) < Q := by exact_mod_cast hQ
  rw [palette_card]
  push_cast
  rw [log_pow, log_mul (by positivity) (by positivity), log_pow, log_pow,
    log_mul pL.ne' (by positivity), log_mul pM.ne' (by positivity), log_pow, log_pow,
    log_mul pF.ne' pB.ne']

theorem palette_budget (S T M n L F B ℓ Q : ℕ) {k j H : ℝ}
    (hM : 0 < M) (hL : 0 < L) (hF : 0 < F) (hB : 0 < B) (hQ : 0 < Q)
    (hk : 1 ≤ k) (hj : 1 ≤ j) (hjk : j ≤ k) (hH : 1 ≤ H)
    (hS : (S:ℝ) ≤ H) (hT : (T:ℝ) ≤ H*k)
    (hm : (M:ℝ) = k*j) (hn : k^2 ≤ (n:ℝ))
    (hℓ : (ℓ:ℝ) ≤ H*j)
    (hl : log (L:ℝ) ≤ H*M)
    (hf : log (F:ℝ) ≤ H*k)
    (hb : log (B:ℝ) ≤ H*k)
    (hq : log (Q:ℝ) ≤ H*k) :
    (Fintype.card (Palette S T M n L F B ℓ Q) : ℝ) ≤
      exp (5*H^3*((n:ℝ)*M)) := by
  have pk : 0 ≤ k := by linarith
  have pH : 0 ≤ H := by linarith
  have pM : (0:ℝ) < M := by exact_mod_cast hM
  have pL : (0:ℝ) < L := by exact_mod_cast hL
  have pF : (0:ℝ) < F := by exact_mod_cast hF
  have pB : (0:ℝ) < B := by exact_mod_cast hB
  have pQ : (0:ℝ) < Q := by exact_mod_cast hQ
  have pc : 0 < (Fintype.card (Palette S T M n L F B ℓ Q):ℝ) := by
    rw [palette_card]; push_cast; positivity
  have hmLog : log (M:ℝ) ≤ H*(n:ℝ)*k := by
    rw [hm, log_mul (by linarith : k ≠ 0) (by linarith : j ≠ 0)]
    have h₁ := log_le_sub_one_of_pos (show 0 < k by linarith)
    have h₂ := log_le_sub_one_of_pos (show 0 < j by linarith)
    have h₃ : (n:ℝ) * k ≥ k^3 := by
      nlinarith [mul_le_mul_of_nonneg_right hn pk]
    have h₄ : (n:ℝ) * k ≤ H*(n:ℝ)*k := by
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) hH) pk
    have h₅ := mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg k)
    nlinarith [sq_nonneg (k-1)]
  apply (log_le_log_iff pc (exp_pos _)).1
  rw [palette_log S T M n L F B ℓ Q hM hL hF hB hQ, log_exp]
  have coarse : (T:ℝ)*(log (L:ℝ) + M * (log (F:ℝ) + log (B:ℝ))) ≤ 3*H^2*((n:ℝ)*M) := by
    calc
      _ ≤ H*k * (H*M + M * (H*k + H*k)) := by
        gcongr
      _ ≤ H*k * (3*H*M*k) := by
        gcongr
        nlinarith [mul_nonneg (mul_nonneg pH pM.le) (sub_nonneg.mpr hk)]
      _ = 3*H^2*(k^2*M) := by ring
      _ ≤ _ := by gcongr
  have fine : (ℓ:ℝ)*(log (M:ℝ) + n * log (Q:ℝ)) ≤ 2*H^2*((n:ℝ)*M) := by
    calc
      _ ≤ H*j * (H*n*k + n * (H*k)) := by gcongr
      _ = 2*H^2*((n:ℝ)*(k*j)) := by ring
      _ = _ := by rw [hm]
  calc
    _ ≤ H * (3*H^2*((n:ℝ)*M) + 2*H^2*((n:ℝ)*M)) := by
      gcongr
    _ = _ := by ring

end E160Upper

#print axioms E160Upper.palette_budget
