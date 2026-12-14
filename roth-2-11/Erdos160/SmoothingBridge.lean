module

public import Erdos160.Sampling
public import Erdos160.CompensatedShifts
/-!
# From multilevel widths to ten simultaneous empirical shifts

The sampling space is the subtype W₂; the tested domain is the subtype H.
Their elements actually enter the same difference indicator used in the
compensated-shifts argument. This establishes finite smoothing without an
assumption that a suitable good sample exists.
-/

@[expose] public section

noncomputable section

namespace Erdos160.Compensated

open Finset Real

variable {G : Type*} [AddCommGroup G]

/-- Probability of the indicator f on a difference against W₂. -/
def hit (W₂ : Finset G) (f : G → ℝ) (x : G) : ℝ :=
  (∑ y ∈ W₂, f (x-y)) / W₂.card

theorem hit_Bernoulli (W₂ : Finset G) (hne : W₂.Nonempty)
    {f : G → ℝ} (hf : ∀ z, f z = 0 ∨ f z = 1) (x : G) :
    Sampling.Bernoulli (fun y : W₂ => f (x - y.val)) (hit W₂ f x) := by
  have hn : 0 < (W₂.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  refine ⟨fun y => hf _, ?_, ?_, ?_⟩
  · apply div_nonneg _ hn.le
    exact sum_nonneg fun y _ => by rcases hf (x-y) with h|h <;> simp [h]
  · unfold hit
    rw [div_le_one hn]
    calc
      _ ≤ ∑ _y ∈ W₂, (1:ℝ) := by
        exact sum_le_sum fun y _ => by rcases hf (x-y) with h|h <;> simp [h]
      _ = _ := by simp
  · rw [Fintype.card_coe, hit, mul_div_cancel₀ _ hn.ne']
    exact sum_coe_sort W₂ (fun y => f (x-y))

theorem sample_error_count (H W₂ : Finset G) (p f : G → ℝ) (ε : ℝ)
    {m : ℕ} (hm : 0 < m) (t : Fin m → W₂) :
    Sampling.bad (fun (x : H) (y : W₂) => f (x.val-y.val)) (fun x => p x.val) ε t =
      ((H.filter fun x => ε < |p x - empirical f (fun i => (t i).val) x|).card : ℝ) := by
  unfold Sampling.bad
  rw [← sum_boole, ← sum_coe_sort H]
  apply sum_congr rfl
  intro x _
  apply if_congr _ rfl rfl
  rw [Sampling.empirical_error_iff hm, abs_sub_comm]
  rfl

/-- Smoothing directly from width bounds. In the terminal regime take
q=1 and derive the only width bound from htotal by subset inclusion. -/
theorem smoothing_from_widths (D D₀ H W W₂ : Finset G)
    (hD : D.Nonempty) (hD₀ : D₀.Nonempty) (hW : W.Nonempty) (hW₂ : W₂.Nonempty)
    (f : G → ℝ) (hf : ∀ z, f z = 0 ∨ f z = 1)
    {m q : ℕ} {ε v δ : ℝ} (hmp : 0 < m) (hq : 1 ≤ q) (he : 0 < ε) (he' : ε ≤ 1)
    (hv : 0 ≤ v) (hle : exp (-2*v) ≤ ε/8)
    (hm : 4*v ≤ (m:ℝ)*(ε^3/16))
    (hwidth : ∀ s : ℕ, 1 ≤ s → s ≤ q →
      (↑(H.filter fun x => exp (-(s:ℝ)) ≤ hit W₂ f x).card : ℝ) ≤ W.card * exp (v*s))
    (htotal : (H.card:ℝ) ≤ W.card * exp (v*q))
    (hsuccess : (1-δ)*W.card ≤ ∑ x ∈ W, hit W₂ f x)
    (hstay : ∀ y ∈ W₂, ∀ t ∈ D₀, y+t ∈ D) :
    ∃ X : Finset G, X ⊆ D₀ ∧ X.Nonempty ∧
      W₂.card^m * D₀.card ≤ 2 * X.card * D.card^m ∧
      ∀ path : ℕ → G, path 0 = 0 →
        (∀ i < 10, ∃ t ∈ X, ∃ t' ∈ X, path (i+1) = path i + (t-t')) →
        (∀ i ≤ 10, ∀ x ∈ W, x + path i ∈ H) →
        (1-δ-40*ε)*W.card ≤ ∑ x ∈ W, hit W₂ f (x+path 10) := by
  classical
  let obs : H → W₂ → ℝ := fun x y => f (x.val-y.val)
  let p : H → ℝ := fun x => hit W₂ f x.val
  have hh : ∀ x, Sampling.Bernoulli (obs x) (p x) :=
    fun x => hit_Bernoulli W₂ hW₂ hf x.val
  have hw : (0:ℝ) < W.card := by exact_mod_cast card_pos.mpr hW
  have widths : ∀ s : ℕ, 1 ≤ s → s ≤ q →
      (↑(univ.filter fun x => exp (-(s:ℝ)) ≤ p x).card : ℝ) ≤ W.card * exp (v*s) := by
    intro s hs hs'
    rw [univ_eq_attach H, filter_attach (fun x => exp (-(s:ℝ)) ≤ hit W₂ f x),
      card_map, card_attach]
    exact hwidth s hs hs'
  have total : (Fintype.card H:ℝ) ≤ W.card * exp (v*q) := by
    rwa [Fintype.card_coe]
  let good₀ := univ.filter fun t : Fin m → W₂ => Sampling.bad obs p ε t ≤ ε*W.card
  have hcount₀ : W₂.card^m ≤ 2 * good₀.card := by
    have hh' := Sampling.good_tuples obs p hh hq he he' hv hw hle hm widths total
    rwa [Fintype.card_coe] at hh'
  let lift : (Fin m → W₂) → (Fin m → G) := fun t i => (t i).val
  have hi : Function.Injective lift := by
    intro t u htu
    funext i
    exact Subtype.ext (congrFun htu i)
  let good := good₀.image lift
  have hcount : W₂.card^m ≤ 2*good.card := by
    rw [show good.card = good₀.card from card_image_of_injective _ hi]
    exact hcount₀
  refine finite_smoothing D D₀ H W W₂ good hD hW₂ hD₀ (hit W₂ f) f ?_ ?_ he.le
    hsuccess ?_ hcount ?_
  · intro z
    rcases hf z with hz|hz <;> simp [hz]
  · intro z
    have h := hit_Bernoulli W₂ hW₂ hf z
    exact ⟨h.prob,h.prob_le⟩
  · intro Y hY
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hY
    have ht' : Sampling.bad obs p ε t ≤ ε*W.card := (mem_filter.mp ht).2
    rw [sample_error_count H W₂ (hit W₂ f) f ε hmp t] at ht'
    exact ht'
  · intro Y hY u hu i
    obtain ⟨t,_,rfl⟩ := mem_image.mp hY
    exact hstay _ (t i).property u hu


/-- Averaging over W₂ preserves a pointwise lower envelope. -/
theorem hit_dominates (W₂ : Finset G) {f φ : G → ℝ} {a : ℝ}
    (h : ∀ z, a * f z ≤ φ z) (x : G) :
    a * hit W₂ f x ≤ hit W₂ φ x := by
  unfold hit
  rw [← mul_div_assoc, mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun y _ => h _) (Nat.cast_nonneg _)

/-- Width estimates plus an indicator lower envelope imply the actual
smoothed-mass lower bound for every ten-fold difference, before averaging
over X. The buffer only has to contain partial sums of length at most ten.
All counts, sample sizes and error constants remain explicit. -/
theorem tenfold_mass (D D₀ H W W₂ : Finset G)
    (hD : D.Nonempty) (hD₀ : D₀.Nonempty) (hW : W.Nonempty) (hW₂ : W₂.Nonempty)
    (f φ : G → ℝ) (hf : ∀ z, f z = 0 ∨ f z = 1)
    {b v : ℝ} {m q : ℕ} (hb : 0 ≤ b) (hφ : ∀ z, (999/1000*b) * f z ≤ φ z)
    (hmp : 0 < m) (hq : 1 ≤ q) (hv : 0 ≤ v) (hle : exp (-2*v) ≤ (1/10^6)/8)
    (hm : 4*v ≤ (m:ℝ)*((1/10^6)^3/16))
    (hwidth : ∀ s : ℕ, 1 ≤ s → s ≤ q →
      (↑(H.filter fun x => exp (-(s:ℝ)) ≤ hit W₂ f x).card : ℝ) ≤ W.card * exp (v*s))
    (htotal : (H.card:ℝ) ≤ W.card * exp (v*q))
    (hsuccess : (1-1/10^8)*W.card ≤ ∑ x ∈ W, hit W₂ f x)
    (hstay : ∀ y ∈ W₂, ∀ t ∈ D₀, y+t ∈ D)
    (hbuf : ∀ i : ℕ, i ≤ 10 → ∀ u v : Fin i → G, (∀ j, u j ∈ D₀) →
      (∀ j, v j ∈ D₀) → ∀ x ∈ W, x + ∑ j, (u j-v j) ∈ H) :
    ∃ X : Finset G, X ⊆ D₀ ∧ X.Nonempty ∧
      W₂.card^m * D₀.card ≤ 2 * X.card * D.card^m ∧
      ∀ u v : Fin 10 → X, 998/1000*b*W.card ≤
        ∑ x ∈ W, hit W₂ φ (x + ∑ i, ((u i).val - (v i).val)) := by
  obtain ⟨X,hX,hXn,hsize,hchain⟩ :=
    smoothing_from_widths D D₀ H W W₂ hD hD₀ hW hW₂ f hf hmp hq
      (ε := 1/10^6) (δ := 1/10^8) (by norm_num) (by norm_num) hv hle hm hwidth htotal
      hsuccess hstay
  refine ⟨X,hX,hXn,hsize,?_⟩
  intro u w
  let step : ℕ → G := fun j => if hj : j < 10 then (u ⟨j,hj⟩).val - (w ⟨j,hj⟩).val else 0
  let path : ℕ → G := fun n => ∑ j ∈ range n, step j
  have hzero : path 0 = 0 := by simp [path]
  have hstep : ∀ i < 10, ∃ t ∈ X, ∃ t' ∈ X, path (i+1) = path i + (t-t') := by
    intro i hi
    refine ⟨_,(u ⟨i,hi⟩).property,_,(w ⟨i,hi⟩).property,?_⟩
    simp only [path, sum_range_succ, step, dif_pos hi]
  have hpath (i : ℕ) (hi : i ≤ 10) :
      path i = ∑ j : Fin i, ((u (Fin.castLE hi j)).val - (w (Fin.castLE hi j)).val) := by
    unfold path
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro j _
    simp only [step, dif_pos (lt_of_lt_of_le j.isLt hi)]
    rfl
  have hstay' : ∀ i ≤ 10, ∀ x ∈ W, x + path i ∈ H := by
    intro i hi x hx
    rw [hpath i hi]
    exact hbuf i hi _ _ (fun j => hX (u (Fin.castLE hi j)).property)
      (fun j => hX (w (Fin.castLE hi j)).property) x hx
  have hfinal := hchain path hzero hstep hstay'
  have hend : path 10 = ∑ i, ((u i).val - (w i).val) := hpath 10 le_rfl
  rw [← hend]
  calc
    _ ≤ (999/1000*b) * ((1-1/10^8-40*(1/10^6)) * W.card) := by
      nlinarith only [mul_nonneg hb (Nat.cast_nonneg (α := ℝ) W.card)]
    _ ≤ (999/1000*b) * ∑ x ∈ W, hit W₂ f (x+path 10) :=
      mul_le_mul_of_nonneg_left hfinal (by positivity)
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun _ _ => hit_dominates W₂ hφ _

end Erdos160.Compensated

#print axioms Erdos160.Compensated.smoothing_from_widths
#print axioms Erdos160.Compensated.tenfold_mass

