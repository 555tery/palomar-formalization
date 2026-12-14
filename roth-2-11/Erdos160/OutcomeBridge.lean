module

public import Erdos160.AuditBridge
public import Erdos160.DensityIncrement

/-!
# Discharging the increment alternative of the audited iteration

The set supplied to the induction is the actual intersection in local
coordinates. In particular, its nonemptiness is deduced from the
normalised lower bound, and the witness of the translation is retained.
-/

@[expose] public section

namespace E160.Audit

open Finset Real Erdos160

noncomputable section

variable {n : ℕ} [NeZero n] {A : Finset (ZMod n)} {x y : Region n}
  {m : ℝ} {z : ZMod n}

theorem box_eq_cyclicBohr (Λ : Finset (Freq n)) (r : ℝ) :
    box Λ r = cyclicBohr Λ r := rfl

theorem Region.B_eq (x : Region n) : x.B = cyclicBohr x.Λ x.ρ := rfl

theorem Region.nonempty (x : Region n) : x.B.Nonempty :=
  cyclicBohr_nonempty x.Λ x.regular.1.le

theorem Gain.pos {α β D : ℝ} (h : Gain m α β D) (hm : 0 < m) (ha : 0 < α) : 0 < β := by
  rcases h with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;> exact lt_of_lt_of_le (by positivity) h

theorem Gain.mono {α β γ D D' : ℝ} (h : Gain m α β D) (hb : β ≤ γ) (hd : D' ≤ D) :
    Gain m α γ D' := by
  rcases h with ⟨h,r⟩ | ⟨h,r⟩ | ⟨h,r⟩ | ⟨h,r⟩
  · exact Or.inl ⟨h.trans hb,hd.trans r⟩
  · exact Or.inr (Or.inl ⟨h.trans hb,hd.trans r⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.trans hb,hd.trans r⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h.trans hb,hd.trans r⟩))

theorem outcome_of_translated (ha : A.Nonempty) (hm : 0 < m)
    (hρ : x.ρ ≤ y.ρ * shrink x.d m)
    (hgain : Gain m (density A x.B) (translatedDensity A y.B z) (y.d-x.d)) :
    Outcome m x A := by
  refine Or.inr ⟨y,translatedPart A y.B z,?_,translatedPart_subset ..,⟨z,?_⟩,hρ,hgain⟩
  · have hh := hgain.pos hm (x.density_pos ha)
    unfold translatedDensity at hh
    rw [lt_div_iff₀ y.B_pos,zero_mul] at hh
    exact card_pos.mp (by exact_mod_cast hh)
  · intro w hw
    rw [add_comm]
    exact (mem_filter.mp hw).2

omit [NeZero n] in
/-- The selected dense subset may be obtained after an intermediate
translation and intersection. First translate back to the original set. -/
theorem translatedDensity_sub {P : Finset (ZMod n)} {t : ZMod n}
    (ht : ∀ u ∈ P, u+t ∈ A) (B : Finset (ZMod n)) (z : ZMod n) :
    translatedDensity P B z ≤ translatedDensity A B (z+t) := by
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro w hw
  obtain ⟨hb,hp⟩ := mem_filter.mp hw
  refine mem_filter.mpr ⟨hb,?_⟩
  rw [add_right_comm]
  exact ht _ hp

theorem Gain.scale {α β D : ℝ} (h : Gain m 1 β D) (ha : 0 ≤ α) : Gain m α (β*α) D := by
  unfold Gain at *
  simp only [mul_one] at h
  rcases h with ⟨h,r⟩ | ⟨h,r⟩ | ⟨h,r⟩ | ⟨h,r⟩
  · exact Or.inl ⟨mul_le_mul_of_nonneg_right h ha,r⟩
  · exact Or.inr (Or.inl ⟨mul_le_mul_of_nonneg_right h ha,r⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨mul_le_mul_of_nonneg_right h ha,r⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨mul_le_mul_of_nonneg_right h ha,r⟩))

variable {P B : Finset (ZMod n)} {t : ZMod n} {M D : ℝ}

/-- The bound on a normalised peak over the auxiliary set P is relative
to |P|/|B|, not |A|/|x.B|. This lemma explicitly accounts for the factor
lost in the initial choice of a centre. -/
theorem outcome_of_peak (ha : A.Nonempty) (hm : 0 < m)
    (ht : ∀ u ∈ P, u+t ∈ A) (hB : B.Nonempty)
    (hden : (9999/10000)*density A x.B ≤ density P B)
    (hρ : x.ρ ≤ y.ρ * shrink x.d m) (hrank : y.d - x.d ≤ D)
    (hgain : Gain m 1 (M*(9999/10000)) D)
    (hpeak : M ≤ cyclicBeta B * (cyclicConv (cyclicMu P) (cyclicMu y.B) z).re) :
    Outcome m x A := by
  have ha' := x.density_pos ha
  have hM : 0 < M := pos_of_mul_pos_left (hgain.pos hm one_pos) (by norm_num)
  have hP : P.Nonempty := by
    have hh := lt_of_lt_of_le (by positivity) hden
    have hb : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr hB
    rw [density,lt_div_iff₀ hb,zero_mul] at hh
    exact card_pos.mp (by exact_mod_cast hh)
  have hβ : cyclicBeta B * density P B = cyclicBeta P := by
    have hb : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr hB
    unfold cyclicBeta density
    field_simp
  apply outcome_of_translated (y := y) (z := z+t) ha hm hρ
  apply (hgain.scale ha'.le).mono _ hrank
  calc M * (9999/10000) * density A x.B
      = M * ((9999/10000) * density A x.B) := mul_assoc .. 
    _ ≤ M * density P B := mul_le_mul_of_nonneg_left hden hM.le
    _ ≤ (cyclicBeta B * (cyclicConv (cyclicMu P) (cyclicMu y.B) z).re) * density P B :=
      mul_le_mul_of_nonneg_right hpeak (by unfold density; positivity)
    _ = translatedDensity P y.B z := by
      rw [mul_right_comm,hβ,y.B_eq,density_conv_bohr hP]
    _ ≤ _ := translatedDensity_sub ht _ _

/-- A smoothed correlation uses the same witness construction. -/
theorem outcome_of_smoothed (ha : A.Nonempty) (hm : 0 < m)
    (ht : ∀ u ∈ P, u+t ∈ A) (hB : B.Nonempty)
    (hden : (9999/10000)*density A x.B ≤ density P B)
    (hρ : x.ρ ≤ y.ρ * shrink x.d m) (hrank : y.d - x.d ≤ D)
    (hgain : Gain m 1 (M*(9999/10000)) D)
    {w : ZMod n → ℂ} (hw : HaarProbability w)
    (hsm : M ≤ cyclicBeta B *
      (cyclicConv w (cyclicConv (cyclicMu P) (cyclicMu y.B)) 0).re) :
    Outcome m x A := by
  obtain ⟨z,hz⟩ := exists_re_peak_of_smoothed hw
    (le_refl (cyclicConv w (cyclicConv (cyclicMu P) (cyclicMu y.B)) 0).re)
  exact outcome_of_peak ha hm ht hB hden hρ hrank hgain
    (hsm.trans (mul_le_mul_of_nonneg_left hz (cyclicBeta_pos hB).le))

/-- The high-mass branch uses Parseval rather than the smoothed correlation. -/
theorem outcome_of_high_mass (ha : A.Nonempty) (hm : 0 < m)
    (ht : ∀ u ∈ P, u+t ∈ A) (hB : B.Nonempty)
    (hden : (9999/10000)*density A x.B ≤ density P B)
    (hρ : x.ρ ≤ y.ρ * shrink x.d m) (hrank : y.d - x.d ≤ D)
    {threshold mass : ℝ} (hgain : Gain m 1 ((threshold*mass)*(9999/10000)) D)
    (S : Finset (ZMod n)) (hth : 0 ≤ threshold)
    (hS : ∀ k ∈ S, threshold ≤ Complex.normSq (cyclicHat (cyclicMu y.B) k))
    (hmass : mass ≤ cyclicBeta B * ∑ k ∈ S, Complex.normSq (cyclicHat (cyclicMu P) k)) :
    Outcome m x A := by
  have ha' := x.density_pos ha
  have hP : P.Nonempty := by
    have hh := lt_of_lt_of_le (by positivity) hden
    have hb : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr hB
    rw [density,lt_div_iff₀ hb,zero_mul] at hh
    exact card_pos.mp (by exact_mod_cast hh)
  obtain ⟨z,hz⟩ := high_mass_increment (cyclicMu P) (cyclicMu y.B) S
    (haar_cyclicMu hP) (haar_cyclicMu y.nonempty) hth hS (le_refl _)
  apply outcome_of_peak (z := z) ha hm ht hB hden hρ hrank hgain
  refine (mul_le_mul_of_nonneg_left hmass hth).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hz (cyclicBeta_pos hB).le

omit [NeZero n] in
/-- The max with 1 in the definition of rank entails no extra cost. -/
theorem bohr_rank_cost {Λ Λ' : Finset (Freq n)} {t : ℕ} (h : Λ'.card ≤ Λ.card + t) :
    bohrRank Λ' - bohrRank Λ ≤ (t:ℝ) := by
  have hc : (Λ'.card:ℝ) ≤ Λ.card + (t:ℝ) := by exact_mod_cast h
  have h1 := one_le_bohrRank Λ
  have hx : (Λ.card:ℝ) ≤ bohrRank Λ := le_max_right _ _
  apply sub_le_iff_le_add.mpr
  change max 1 (Λ'.card:ℝ) ≤ _
  exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) t]) (by linarith)
  
theorem rank_diff_le {t : ℕ} (h : y.Λ.card ≤ x.Λ.card + t) : y.d - x.d ≤ (t:ℝ) :=
  bohr_rank_cost h

/-- A cheap smoothed exit after a non-heavy phase. -/
theorem gain_cheap {b : ℝ} (hb : 995/1000 * (21/20) ≤ b)
    (hM : 9969/10000*b ≤ M) (hD : D ≤ 10^40*m^3) :
    Gain m 1 (M*(9999/10000)) D :=
  Or.inl ⟨by linarith,hD⟩

/-- A Parseval exit when the available spectral mass exceeds √m. -/
theorem gain_mass {θ S : ℝ} (hθ : 999/1000 ≤ θ)
    (hS : √m ≤ S) (hD : D ≤ 10^40*(√m)^7) :
    Gain m 1 ((θ*S)*(9999/10000)) D :=
  Or.inr (Or.inl ⟨by nlinarith [sqrt_nonneg m],hD⟩)

/-- A direct smoothed exit in the second regime. -/
theorem gain_second {b : ℝ} (hb : 995/1000 * exp (√m/1000) ≤ b)
    (hM : 9969/10000*b ≤ M) (hD : D ≤ 10^40*(√m)^7*log m) :
    Gain m 1 (M*(9999/10000)) D :=
  Or.inr (Or.inr (Or.inl ⟨by linarith [exp_pos (√m/1000)],hD⟩))

/-- A direct smoothed exit after the final heavy sift. -/
theorem gain_heavy {b : ℝ} (hb : 995/1000 * exp (√m*log m/1000) ≤ b)
    (hM : 9969/10000*b ≤ M) (hD : D ≤ 10^40*m^4) :
    Gain m 1 (M*(9999/10000)) D :=
  Or.inr (Or.inr (Or.inr ⟨by linarith [exp_pos (√m*log m/1000)],hD⟩))

end
end E160.Audit
