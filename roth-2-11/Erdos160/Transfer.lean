module

public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Erdős 160: an exact finite transfer and its asymptotic consequence

Only the two transfer statements are proved here. The asymptotic result takes the
quantitative Roth bound as an explicit hypothesis. The finite inequality is
unconditional. Mathlib's `rothNumberNat M` uses the interval [0,M); we shift
the colour classes by one, without changing any progression.
-/

@[expose] public section

namespace E160

open Finset Filter Real

/-- A map on the positive interval [1,N], extended arbitrarily outside it.
The colours on this interval are numbered 0,...,k-1. -/
def Good (N k : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ a, 1 ≤ a → a ≤ N → f a < k) ∧
  ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 3*d ≤ N →
    3 ≤ ({f a, f (a+d), f (a+2*d), f (a+3*d)} : Finset ℕ).card

/-- The minimum over precisely the feasible numbers of colours. -/
noncomputable def h (N : ℕ) : ℕ := sInf {k : ℕ | ∃ f, Good N k f}

/-- Ceiling of 2N/3, using integer arithmetic only. -/
def initial (N : ℕ) : ℕ := (2*N+2)/3

theorem h_attained (N : ℕ) : ∃ f, Good N (h N) f := by
  apply Nat.sInf_mem (s := {k : ℕ | ∃ f, Good N k f})
  refine ⟨N+1, id, fun _ _ i => Nat.lt_succ_of_le i, ?_⟩
  intro a d _ hd _
  change 3 ≤ ({a, a+d, a+2*d, a+3*d} : Finset ℕ).card
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · norm_num
  all_goals simp only [mem_insert, mem_singleton]; omega

/-- The fourth point is always available, even in the two rounding edge cases. -/
theorem extend_right {N a d : ℕ} (ha : 1 ≤ a) (hend : a+2*d ≤ initial N) :
    a + 3*d ≤ N := by
  unfold initial at hend
  omega

theorem no_mono {N k : ℕ} {f : ℕ → ℕ} (hf : Good N k f)
    {a d : ℕ} (ha : 1 ≤ a) (hd : 0 < d) (hend : a+2*d ≤ initial N)
    (h₁ : f (a+d) = f a) (h₂ : f (a+2*d) = f a) : False := by
  have hh := hf.2 a d ha hd (extend_right ha hend)
  rw [h₁, h₂, insert_idem, insert_idem] at hh
  have hh' := card_insert_le (f a) ({f (a+3*d)} : Finset ℕ)
  rw [card_singleton] at hh'
  omega

theorem fibre_free {N k : ℕ} {f : ℕ → ℕ} (hf : Good N k f) (j : ℕ) :
    ThreeAPFree (({x ∈ range (initial N) | f (x+1) = j} : Finset ℕ) : Set ℕ) := by
  have increasing : ∀ a b c : ℕ, a < b → a+c = b+b → c < initial N →
      f (a+1) = j → f (b+1) = j → f (c+1) = j → False := by
    intro a b c hlt heq hc ha hb hc'
    apply no_mono hf (a := a+1) (d := b-a) (by omega) (by omega) (by omega)
    · rw [show a+1+(b-a) = b+1 by omega, ha, hb]
    · rw [show a+1+2*(b-a) = c+1 by omega, ha, hc']
  intro a ha b hb c hc he
  simp only [mem_coe, mem_filter, mem_range] at ha hb hc
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact increasing a b c hlt he hc.1 ha.2 hb.2 hc.2
  · exact increasing c b a (by omega) (by omega) ha.1 hc.2 hb.2 ha.2

/-- No asymptotic hypothesis: the exact transfer on every finite interval. -/
theorem finite_transfer (N : ℕ) : initial N ≤ h N * rothNumberNat (initial N) := by
  obtain ⟨f, hf⟩ := h_attained N
  let c : ℕ → ℕ := fun x => f (x+1)
  have cmap : Set.MapsTo c (↑(range (initial N))) (↑(range (h N))) := by
    intro x hx
    simp only [mem_coe, mem_range, initial] at hx ⊢
    exact hf.1 (x+1) (by omega) (by omega)
  calc
    initial N = (range (initial N)).card := (card_range _).symm
    _ = ∑ j ∈ range (h N), #{x ∈ range (initial N) | c x = j} :=
      card_eq_sum_card_fiberwise cmap
    _ ≤ (range (h N)).card • rothNumberNat (initial N) := by
      apply sum_le_card_nsmul
      intro j _
      exact ThreeAPFree.le_rothNumberNat _ (fibre_free hf j)
        (fun _ hx => mem_range.mp (mem_filter.mp hx).1) rfl
    _ = _ := by rw [card_range, smul_eq_mul]

/-- At one scale, any exponential density upper bound yields the inverse
exponential lower bound on the number of colours, with no prefactor. -/
theorem transfer_scale {N : ℕ} {x : ℝ} (hN : 1 ≤ N)
    (hr : (rothNumberNat (initial N) : ℝ) ≤ initial N * exp (-x)) :
    exp x ≤ (h N : ℝ) := by
  have hM : 0 < initial N := by unfold initial; omega
  have hM' : (0 : ℝ) < initial N := by exact_mod_cast hM
  have ha : (initial N : ℝ) ≤ h N * (rothNumberNat (initial N) : ℝ) := by
    exact_mod_cast finite_transfer N
  apply le_of_mul_le_mul_left _ hM'
  calc
    (initial N : ℝ) * exp x ≤ h N * (rothNumberNat (initial N) : ℝ) * exp x :=
      mul_le_mul_of_nonneg_right ha (exp_pos x).le
    _ ≤ h N * ((initial N : ℝ) * exp (-x)) * exp x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)) (exp_pos x).le
    _ = (initial N : ℝ) * h N := by
      rw [mul_assoc, mul_assoc, ← exp_add, neg_add_cancel, exp_zero]
      ring

theorem log_initial {N : ℕ} (hN : 4 ≤ N) :
    log (N : ℝ) ≤ 2 * log (initial N : ℝ) := by
  have hM : 2 ≤ initial N := by unfold initial; omega
  have hh : N ≤ 2 * initial N := by unfold initial; omega
  have hh' : N ≤ (initial N)^2 :=
    hh.trans (by rw [sq]; exact Nat.mul_le_mul_right _ hM)
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog := log_le_log hpos (show (N : ℝ) ≤ (initial N : ℝ)^2 by exact_mod_cast hh')
  rw [log_pow] at hlog
  norm_num at hlog
  exact hlog

/-- The density theorem whose proof, not this transfer, is the main analytic task. -/
def RothExponent (r : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    (rothNumberNat n : ℝ) ≤ n * exp (-(c * (log (n : ℝ)) ^ r))

/-- The corresponding asymptotic lower bound for Erdős 160. -/
def ColourExponent (r : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    exp (c * (log (n : ℝ)) ^ r) ≤ (h n : ℝ)

/-- Uniform for all positive real exponents. -/
theorem transfer {r : ℝ} (hr : 0 ≤ r) (hyp : RothExponent r) : ColourExponent r := by
  obtain ⟨c, hc, hroth⟩ := hyp
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hroth
  have h2 : (0 : ℝ) < 2 ^ r := by positivity
  refine ⟨c / 2 ^ r, div_pos hc h2, eventually_atTop.mpr ⟨2*n₀+4, ?_⟩⟩
  intro n hn
  have hM : n₀ ≤ initial n := by unfold initial; omega
  refine le_trans ?_ (transfer_scale (by omega) (hn₀ _ hM))
  apply exp_le_exp.mpr
  have hp := rpow_le_rpow (log_natCast_nonneg n) (log_initial (show 4 ≤ n by omega)) hr
  rw [mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (log_natCast_nonneg _)] at hp
  calc
    _ ≤ c / 2 ^ r * (2 ^ r * log (initial n : ℝ) ^ r) :=
      mul_le_mul_of_nonneg_left hp (div_pos hc h2).le
    _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ h2.ne']

/-- The precise conditional implication requested, not an unconditional bound. -/
theorem transfer_two_elevenths :
    RothExponent (2 / 11) → ColourExponent (2 / 11) :=
  transfer (by norm_num)

end E160

