module

public import Erdos160.PhasePolicy
public import Erdos160.SmoothingBridge
/-!
# From a completed phase to uniformly large shifted double sums

All indicator, level, mass and collision statements use the same pair W.
There is no assumed random sample, successful shift, level decomposition
or lower bound for the mass in the conclusion.
-/

@[expose] public section

noncomputable section

namespace Erdos160.PhasePolicy

open Finset Real Sifting Compensated

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem phi_translate (A : Finset G) (a : ℝ) (x y : G) :
    phi A a (x-y) 0 = phi A a x y := by
  have he : (shifts A (x-y) ∩ shifts A 0).card = (shifts A x ∩ shifts A y).card := by
    refine card_bij (fun z _ => z+y) ?_ ?_ ?_
    · intro z hz
      simp only [mem_inter, mem_shifts] at hz ⊢
      rw [show x-(z+y) = x-y-z by abel, show y-(z+y) = 0-z by abel]
      exact hz
    · exact fun _ _ _ _ h => add_right_cancel h
    · intro z hz
      refine ⟨z-y, ?_, sub_add_cancel z y⟩
      simp only [mem_inter, mem_shifts] at hz ⊢
      rw [show x-y-(z-y) = x-z by abel, show 0-(z-y) = y-z by abel]
      exact hz
  rw [phi, phi, he]

def levelIndicator (A : Finset G) (a θ : ℝ) (z : G) : ℝ :=
  if θ ≤ phi A a z 0 then 1 else 0

theorem hit_levelIndicator (A W : Finset G) (a θ : ℝ) (x : G) :
    hit W (levelIndicator A a θ) x =
      ((W.filter fun y => θ ≤ phi A a x y).card:ℝ) / W.card := by
  simp only [hit, levelIndicator, phi_translate, sum_boole]

theorem level_eq_hits (A H : Finset G) {W : Finset G} (hW : W.Nonempty)
    (a θ : ℝ) (s : ℕ) :
    level A a H W θ s = H.filter fun x => exp (-(s:ℝ)) ≤ hit W (levelIndicator A a θ) x := by
  ext x
  simp only [level, mem_filter, hit_levelIndicator, le_div_iff₀ (real_card_pos hW)]

theorem success_of_bad {A U V : Finset G} {a θ δ : ℝ} (hV : V.Nonempty)
    (hbad : (((U ×ˢ V).filter fun z => phi A a z.1 z.2 < θ).card:ℝ) ≤
      δ * ((U.card:ℝ) * V.card)) :
    (1-δ)*U.card ≤ ∑ x ∈ U, hit V (levelIndicator A a θ) x := by
  have he :
      (∑ x ∈ U, ∑ y ∈ V, levelIndicator A a θ (x-y)) +
        (((U ×ˢ V).filter fun z => phi A a z.1 z.2 < θ).card:ℝ) =
      (U.card:ℝ) * V.card := by
    rw [← sum_boole, sum_product, ← sum_add_distrib]
    calc
      _ = ∑ _x ∈ U, ∑ _y ∈ V, (1:ℝ) := by
        apply sum_congr rfl
        intro x _
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro y _
        by_cases h : θ ≤ phi A a x y
        · simp [levelIndicator, phi_translate, h, not_lt.mpr h]
        · simp [levelIndicator, phi_translate, h, lt_of_not_ge h]
      _ = _ := by simp
  simp only [hit, ← sum_div]
  rw [le_div_iff₀ (real_card_pos hV)]
  linarith only [he, hbad]

/-- The ceiling used for both the multilevel and terminal regimes. -/
def sampleCount (v : ℝ) : ℕ := ⌈64 * (10:ℝ)^18 * v⌉₊

theorem sampler_parameters {v : ℝ} (hv : 15 ≤ v) :
    0 < sampleCount v ∧ exp (-2*v) ≤ (1/10^6)/8 ∧
      4*v ≤ (sampleCount v:ℝ)*((1/10^6)^3/16) := by
  have hm : 64 * (10:ℝ)^18 * v ≤ (sampleCount v:ℝ) := Nat.le_ceil _
  have he' : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have hpow : (2:ℝ)^(30:ℕ) ≤ exp 30 := by
    simpa using (pow_le_pow_left₀ (by norm_num) he' 30).trans_eq (exp_nat_mul 1 30).symm
  refine ⟨?_, ?_, by linarith only [hm]⟩
  · have hs : (0:ℝ) < sampleCount v := by linarith
    exact Nat.cast_pos.mp hs
  · calc
      exp (-2*v) ≤ exp (-30) := exp_le_exp.mpr (by linarith)
      _ ≤ ((2:ℝ)^(30:ℕ))⁻¹ := by rw [exp_neg]; exact inv_anti₀ (by positivity) hpow
      _ ≤ _ := by norm_num

variable {A D D₀ : Finset G} {H : ℕ → Finset G} {a b v budget η : ℝ}
    {q i : ℕ} {W : Pair G}

/-- A completed phase gives an actual common shift set. All pairs of ten
tuples work, not just some tuple. There is no restriction on the cardinality
of W relative to D beyond those in Ready. -/
theorem Ready.tenfold (h : Ready A D H a q v budget η i b W)
    (hD : D.Nonempty) (hD₀ : D₀.Nonempty) (ha : 0 < a) (hb : 0 ≤ b)
    (hq : 1 ≤ q) (hv : 15 ≤ v)
    (hstay : ∀ y ∈ H i, ∀ t ∈ D₀, y+t ∈ D)
    (hbuf : ∀ j : ℕ, j ≤ 10 → ∀ u w : Fin j → G, (∀ k, u k ∈ D₀) →
      (∀ k, w k ∈ D₀) → ∀ x ∈ H i, x + ∑ k, (u k-w k) ∈ H (i+1)) :
    ∃ X : Finset G, X ⊆ D₀ ∧ X.Nonempty ∧
      W.2.card^(sampleCount v) * D₀.card ≤ 2 * X.card * D.card^(sampleCount v) ∧
      ∀ u w : Fin 10 → X, 998/1000*b*((W.1.card:ℝ)*W.2.card) ≤
        ∑ x ∈ W.1, ∑ y ∈ W.2, phi A a (x + ∑ j, ((u j).val - (w j).val)) y := by
  obtain ⟨hm, he, hm'⟩ := sampler_parameters hv
  let θ := (1-η)*b
  let f := levelIndicator A a θ
  let φ := fun z => phi A a z 0
  have hf (z) : f z = 0 ∨ f z = 1 := by unfold f levelIndicator; split <;> simp
  have hφ (z) : (999/1000*b) * f z ≤ φ z := by
    unfold f levelIndicator φ
    split
    · rename_i hz
      have hh := mul_le_mul_of_nonneg_right h.hη hb
      unfold θ at hz
      linarith only [hh, hz]
    · rw [mul_zero]
      exact phi_nonneg A ha _ _
  have hw (s : ℕ) (hs : 1 ≤ s) (hs' : s ≤ q) :
      ((↑((H (i+1)).filter fun x => exp (-(s:ℝ)) ≤ hit W.2 f x).card):ℝ) ≤
        W.1.card * exp (v*s) := by
    rw [← level_eq_hits A _ h.hW₂ a θ]
    exact h.hwidth s hs hs'
  obtain ⟨X,hX,hXn,hsize,hchain⟩ :=
    tenfold_mass D D₀ (H (i+1)) W.1 W.2 hD hD₀ h.hW₁ h.hW₂ f φ hf hb hφ hm hq
      (by linarith only [hv]) he hm' hw h.htotal (success_of_bad h.hW₂ h.hbad)
      (fun _ hy => hstay _ (h.hsub₂ hy)) (fun j hj u w hu hw _ hx =>
        hbuf j hj u w hu hw _ (h.hsub₁ hx))
  refine ⟨X, hX, hXn, hsize, ?_⟩
  intro u w
  have hh := hchain u w
  simp only [hit, φ, phi_translate, ← sum_div] at hh
  rw [le_div_iff₀ (real_card_pos h.hW₂), mul_assoc _ (W.1.card:ℝ)] at hh
  exact hh

end Erdos160.PhasePolicy

#print axioms Erdos160.PhasePolicy.Ready.tenfold
