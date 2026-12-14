module

public import E160Upper.BlockPalette
public import E160Upper.Digits

/-!
# From finite block colourings to all intervals
-/

@[expose] public section

namespace E160Upper

open Filter Real

theorem upper_of_blocks
    (h : ∀ᶠ j : ℕ in atTop, ∀ k q m n D : ℕ, k = 2^j → q = 1+6*4^k →
      m = k*j → n = 10^8*k^2 → D = m*n →
      ∃ g : (Fin D → Fin q) → BlockPalette 1024 j k q m n D, AvoidsNested g) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∃ k : ℕ,
      (k : ℝ) ≤ exp (C * log (N:ℝ) ^ (3/4:ℝ) * log (log (N:ℝ)) ^ (1/4:ℝ)) ∧
      ∃ f : ℕ → Fin k, ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 3*d ≤ N →
        3 ≤ ({f a, f (a+d), f (a+2*d), f (a+3*d)} : Finset (Fin k)).card := by
  apply upper_of_scales
  apply scales_of_digit_palette (5*((10:ℝ)^12)^3) (by positivity)
  filter_upwards [h,eventually_ge_atTop (10:ℕ)] with j h₀ hj
  let k := (2:ℕ)^j
  let q := 1+6*4^k
  let m := k*j
  let n := 10^8*k^2
  let D := m*n
  have hk : k = 2^j := rfl
  have hu : q ≤ 7 * 4^k := by
    have h₁ : 0 < (4:ℕ)^k := by positivity
    unfold q
    omega
  have hl : 4^k ≤ q := by unfold q; omega
  have ho : Odd q := ⟨3*4^k, by unfold q; ring⟩
  obtain ⟨g,hg⟩ := h₀ k q m n D rfl rfl rfl rfl rfl
  exact ⟨q,D,Fintype.card (BlockPalette 1024 j k q m n D),hl,hu,rfl,
    block_palette_budget (by norm_num) hj hk hu rfl rfl rfl,
    digitColoring g hg ho⟩

end E160Upper

