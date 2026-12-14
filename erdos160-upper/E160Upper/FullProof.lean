module

public import E160Upper.CentreGlue
public import E160Upper.Interpolation
public import E160Upper.Nested
public import E160Upper.Mixing

/-!
# An unconditional upper bound for Erdős problem 160

The digit colour, thin-shell colour, and asymptotic interpolation are
separate. The theorem claims neither a matching lower bound nor the
corresponding stronger assertion for every progression length.
-/

@[expose] public section

namespace E160Upper

open scoped BigOperators
open Filter Real

theorem blocks_at_scale {j k q m n D : ℕ} (hj : 10 ≤ j)
    (hk : k = 2^j) (hq : q = 1+6*4^k) (hm : m = k*j)
    (hn : n = 10^8*k^2) (hD : D = m*n) :
    ∃ g : (Fin D → Fin q) → BlockPalette 1024 j k q m n D, AvoidsNested g := by
  obtain ⟨hk0,hqodd,hm4,hmD,hD4,hq7,hlq,hnr,hn1024,hD1,hm1⟩ :=
    dyadic_parameter_bounds hj hk hq hm hn hD
  have hD' : D = 2^j*j*(10^8*(2^j)^2) := by rw [hD,hm,hn,hk]
  have hcap : D^2*k*q ≤ 4^(5*k) := by
    rw [hk] at hq7 ⊢
    exact scales_capacity hj hD' hq7
  have hpq : 1 ≤ q := by rw [hq]; omega
  obtain ⟨V,W,hW,hV,hmix⟩ := Mixing.mixing_exists hm1 hn1024 hD (by omega) hpq hcap
  have hδ : (1/10000 : ℝ) * (1/(k:ℝ)^2) ≤ 1 := by
    have hh := centre_radius_parameters (by omega : 1 ≤ k) hnr
    exact hh.2.1.le
  exact nested_palette V W (by omega) (by omega) (by omega) le_rfl hδ hW hV hmix
    (fun b => labels_at_scale hj hk hq hm hn hD (scaledBox q (V b) W))

/-- For every sufficiently large N there is a colouring of [1,N] with at
most exp(C (log N)^(3/4) (log log N)^(1/4)) colours, with C absolute, such
that each four-term progression uses at least three colours. -/
theorem upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∃ k : ℕ,
      (k : ℝ) ≤ exp (C * log (N:ℝ) ^ (3/4:ℝ) * log (log (N:ℝ)) ^ (1/4:ℝ)) ∧
      ∃ f : ℕ → Fin k, ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 3*d ≤ N →
        3 ≤ ({f a, f (a+d), f (a+2*d), f (a+3*d)} : Finset (Fin k)).card := by
  apply upper_of_blocks
  filter_upwards [eventually_ge_atTop (10:ℕ)] with j hj
  intro k q m n D hk hq hm hn hD
  exact blocks_at_scale hj hk hq hm hn hD

end E160Upper

#print axioms E160Upper.blocks_at_scale
#print axioms E160Upper.upper
