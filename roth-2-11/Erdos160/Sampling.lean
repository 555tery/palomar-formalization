module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

/-!
# Finite empirical sampling for multilevel sifting

All samples are ordered tuples, with replacement, of elements of a finite
set (implemented as a finite type). We count outcomes, without invoking
any independence hypothesis or a concentration oracle. The absolute
constants are intentionally loose. Bounds on layer sizes are inputs.
-/

@[expose] public section

noncomputable section

namespace Erdos160.Sampling

open Finset Real

variable {Ω : Type*} [Fintype Ω]

/-- Exponential Markov on the uniform product space. -/
theorem chernoff (m : ℕ) (f : Ω → ℝ) {a d b : ℝ} (ha : 0 ≤ a)
    (hmgf : (∑ x, exp (a * f x)) ≤ Fintype.card Ω * exp b) :
    (∑ t : Fin m → Ω, if (m:ℝ) * d < ∑ i, f (t i) then (1:ℝ) else 0)
      ≤ (Fintype.card Ω : ℝ)^m * exp ((m:ℝ) * (b-a*d)) := by
  calc
    _ ≤ ∑ t : Fin m → Ω, exp (-(a * ((m:ℝ)*d))) * ∏ i, exp (a * f (t i)) := by
      refine sum_le_sum fun t _ => ?_
      rw [← Real.exp_sum, ← mul_sum, ← Real.exp_add]
      split
      · rename_i h
        rw [Real.one_le_exp_iff]
        linarith only [mul_le_mul_of_nonneg_left h.le ha]
      · exact (exp_pos _).le
    _ = exp (-(a * ((m:ℝ)*d))) * (∑ x, exp (a * f x)) ^ m := by
      rw [← mul_sum, ← Fintype.prod_sum (κ := fun _ : Fin m => Ω)
        (fun _ x => exp (a * f x))]
      simp
    _ ≤ exp (-(a * ((m:ℝ)*d))) * ((Fintype.card Ω:ℝ) * exp b)^m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (sum_nonneg fun i _ => (exp_pos _).le) hmgf m) (exp_pos _).le
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
      congr 2
      ring

/-- Elementary upper envelope, valid also for negative arguments. -/
theorem exp_quad {x : ℝ} (hx : x ≤ 1/2) : exp x ≤ 1 + x + 2*x^2 := by
  have hh : exp x * (1-x) ≤ 1 := by
    calc
      _ ≤ exp x * exp (-x) := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        simpa [sub_eq_add_neg, add_comm] using add_one_le_exp (-x)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, exp_zero]
  apply le_of_mul_le_mul_right _ (show 0 < 1-x by linarith)
  nlinarith only [hh, mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)]

theorem mgf_center (f : Ω → ℝ) (hf : ∀ i, |f i| ≤ 1) (hz : ∑ i, f i = 0)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2) :
    (∑ x, exp (a * f x)) ≤ Fintype.card Ω * exp (2*a^2) := by
  calc
    _ ≤ ∑ i, (exp (2*a^2) + a * f i) := by
      refine sum_le_sum fun i _ => ?_
      have hx : a * f i ≤ 1/2 := (mul_le_of_le_one_right ha (abs_le.mp (hf i)).2).trans ha'
      have hs := sq_le_sq.mpr (show |f i| ≤ |(1:ℝ)| by simpa using hf i)
      have hh := exp_quad hx
      rw [mul_pow] at hh
      nlinarith only [hh, mul_le_mul_of_nonneg_left hs (sq_nonneg a), Real.add_one_le_exp (2*a^2)]
    _ = _ := by rw [sum_add_distrib, ← mul_sum, hz]; simp

/-- Exponential two-sided sum bound. -/
theorem two_sided (m : ℕ) (f : Ω → ℝ) {a d b : ℝ} (ha : 0 ≤ a)
    (hp : (∑ x, exp (a * f x)) ≤ Fintype.card Ω * exp b)
    (hn : (∑ x, exp (a * -f x)) ≤ Fintype.card Ω * exp b) :
    (∑ t : Fin m → Ω, if (m:ℝ)*d < |∑ i, f (t i)| then (1:ℝ) else 0)
      ≤ (Fintype.card Ω : ℝ)^m * (2 * exp ((m:ℝ) * (b-a*d))) := by
  have hh := chernoff (d := d) m f ha hp
  have hg := chernoff (d := d) m (fun i => -f i) ha hn
  have h := add_le_add hh hg
  rw [← sum_add_distrib] at h
  refine le_trans (b := _) ?_ (h.trans ?_)
  · refine sum_le_sum fun t _ => ?_
    rw [sum_neg_distrib]
    by_cases h : (m:ℝ) * d < |∑ i, f (t i)|
    · rw [if_pos h]
      rcases lt_abs.mp h with h' | h'
      · rw [if_pos h']; split <;> norm_num
      · rw [if_pos (show (m:ℝ)*d < -(∑ i, f (t i)) by linarith only [h'])]
        split <;> norm_num
    · rw [if_neg h]; split <;> split <;> norm_num
  · exact le_of_eq (by ring)

/-- Uniform two-sided concentration, with a weaker constant than sharp Hoeffding. -/
theorem centered_tail (m : ℕ) (f : Ω → ℝ) (hf : ∀ i, |f i| ≤ 1) (hz : ∑ i, f i = 0)
    {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1) :
    (∑ t : Fin m → Ω, if (m:ℝ)*ε < |∑ i, f (t i)| then (1:ℝ) else 0)
      ≤ (Fintype.card Ω : ℝ)^m * (2 * exp (-(m:ℝ) * ε^2 / 8)) := by
  have h₁ : 0 ≤ ε / 4 := by positivity
  have h₂ : ε / 4 ≤ 1/2 := by linarith
  have h := two_sided (d := ε) m f h₁ (mgf_center f hf hz h₁ h₂)
    (mgf_center (fun i => -f i) (fun i => by simpa using hf i) (by simp [hz]) h₁ h₂)
  rw [show (m:ℝ) * (2 * (ε/4)^2 - ε/4*ε) = -(m:ℝ)*ε^2/8 by ring] at h
  exact h

/-- A Bernoulli observable with given exact finite mean. -/
structure Bernoulli (f : Ω → ℝ) (p : ℝ) : Prop where
  values : ∀ i, f i = 0 ∨ f i = 1
  prob : 0 ≤ p
  prob_le : p ≤ 1
  mean : ∑ i, f i = (Fintype.card Ω:ℝ) * p

theorem Bernoulli.bounded {f : Ω → ℝ} {p : ℝ} (h : Bernoulli f p) (i : Ω) :
    |f i - p| ≤ 1 := by
  rcases h.values i with hi|hi <;> rw [hi, abs_le] <;> constructor <;> linarith [h.prob, h.prob_le]

theorem Bernoulli.center_sum {f : Ω → ℝ} {p : ℝ} (h : Bernoulli f p) :
    ∑ i, (f i - p) = 0 := by
  rw [sum_sub_distrib, h.mean]
  simp

/-- Number of bad tuples for this single point, in real arithmetic. -/
def errors (m : ℕ) (f : Ω → ℝ) (p ε : ℝ) : ℝ :=
  ∑ t : Fin m → Ω, if (m:ℝ) * ε < |∑ i, (f (t i)-p)| then (1:ℝ) else 0

/-- Counting bound on the rare-event tail. Exponential tilting at s rather
than the binomial union bound also controls the negative tail. -/
theorem rare_tail {f : Ω → ℝ} {p s ε : ℝ} (m : ℕ) (h : Bernoulli f p)
    (hs : 0 ≤ s) (hsp : p ≤ exp (-s)) :
    errors m f p ε ≤ (Fintype.card Ω:ℝ)^m * (2 * exp ((m:ℝ) * (1-s*ε))) := by
  have h₁ : p * exp s ≤ 1 := by
    calc
      _ ≤ exp (-s) * exp s := mul_le_mul_of_nonneg_right hsp (exp_pos s).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, exp_zero]
  have h₂ : p*s ≤ 1 :=
    (mul_le_mul_of_nonneg_left (show s ≤ exp s by linarith [add_one_le_exp s]) h.prob).trans h₁
  apply two_sided m (fun i => f i - p) hs
  · calc
      _ ≤ ∑ i, (1 + f i * exp s) := by
        refine sum_le_sum fun i _ => ?_
        rcases h.values i with hi|hi
        · rw [hi, zero_mul, add_zero, Real.exp_le_one_iff]
          exact mul_nonpos_of_nonneg_of_nonpos hs (by linarith [h.prob])
        · rw [hi, one_mul]
          have he : exp (s*(1-p)) ≤ exp s :=
            Real.exp_le_exp.mpr (mul_le_of_le_one_right hs (by linarith [h.prob]))
          linarith only [he]
      _ = (Fintype.card Ω:ℝ) * (1+p*exp s) := by
        rw [sum_add_distrib, ← sum_mul, h.mean, sum_const, card_univ, nsmul_eq_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [h₁, add_one_le_exp 1]) (by positivity)
  · calc
      _ ≤ ∑ _i : Ω, exp 1 := by
        refine sum_le_sum fun i _ => Real.exp_le_exp.mpr ?_
        rcases h.values i with hi|hi <;> rw [hi] <;> nlinarith
      _ = _ := by simp

/-- The uniform stratified tail used by the multilevel proof, with
c_ε = ε^3/16. The parameter s may even be a nonnegative real. -/
theorem stratified_tail {f : Ω → ℝ} {p s ε : ℝ} (m : ℕ) (h : Bernoulli f p)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hs : 0 ≤ s) (hsp : p ≤ exp (-s)) :
    errors m f p ε ≤ (Fintype.card Ω:ℝ)^m * (2 * exp (-(m:ℝ) * (ε^3/16) * s)) := by
  rcases le_total (s*ε) 2 with hsmall|hlarge
  · have hh := centered_tail m (fun i => f i - p) h.bounded h.center_sum he he'
    apply le_trans hh
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hsmall (show 0 ≤ (m:ℝ)*ε^2 by positivity)]
  · apply le_trans (rare_tail m h hs hsp)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hc : ε^3 ≤ ε := by
      nlinarith [mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr he')]
    have hh : 1 - s*ε ≤ -(ε^3/16)*s := by
      nlinarith only [hlarge, mul_le_mul_of_nonneg_right hc hs]
    nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (m:ℝ) by positivity)]

variable {Ξ : Type*} [Fintype Ξ]

/-- Layer zero contains probabilities above e^(-2), and layer q-1
also includes the low-probability remainder. The width hypothesis
comes directly from the absence of an expansion. -/
theorem layers (p : Ξ → ℝ) {v W : ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hv : 0 ≤ v) (hw : 0 ≤ W)
    (hwidth : ∀ s : ℕ, 1 ≤ s → s ≤ q →
      (↑(univ.filter fun x => exp (-(s:ℝ)) ≤ p x).card : ℝ) ≤ W * exp (v*s))
    (htotal : (Fintype.card Ξ:ℝ) ≤ W * exp (v*q)) :
    ∃ ℓ : Ξ → ℕ, (∀ x, ℓ x < q) ∧ (∀ x, ℓ x = 0 ∨ p x ≤ exp (-((ℓ x:ℝ)+1))) ∧
      ∀ n : ℕ, (↑(univ.filter fun x => ℓ x = n).card : ℝ) ≤ W * exp (2*v*((n:ℝ)+1)) := by
  let P (x : Ξ) (n : ℕ) := exp (-((n:ℝ)+2)) ≤ p x ∨ q ≤ n+1
  have hex : ∀ x, ∃ n : ℕ, P x n := fun x => ⟨q-1, Or.inr (by omega)⟩
  classical
  let ℓ := fun x => Nat.find (hex x)
  refine ⟨ℓ, ?_, ?_, ?_⟩
  · intro x
    have hh : ℓ x ≤ q-1 := Nat.find_min' (hex x) (show P x (q-1) from Or.inr (by omega))
    omega
  · intro x
    by_cases h : ℓ x = 0
    · exact Or.inl h
    · right
      have hh : ¬P x (ℓ x-1) := Nat.find_min (hex x) (show ℓ x-1 < ℓ x by omega)
      have hh' : ¬exp (-(((ℓ x-1 : ℕ):ℝ)+2)) ≤ p x := fun h' => hh (Or.inl h')
      rw [Nat.cast_sub (show 1 ≤ ℓ x by omega), Nat.cast_one,
        show (ℓ x:ℝ)-1+2 = (ℓ x:ℝ)+1 by ring] at hh'
      exact (lt_of_not_ge hh').le
  · intro n
    by_cases h : q ≤ n+1
    · have hq' : (q:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast h
      calc
        _ ≤ (Fintype.card Ξ : ℝ) := by exact_mod_cast Finset.card_le_univ _
        _ ≤ _ := by
          refine htotal.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hw)
          have hh := mul_nonneg hv (show 0 ≤ (n:ℝ)+1 by positivity)
          nlinarith only [mul_le_mul_of_nonneg_left hq' hv, hh]
    · have hs : (univ.filter fun x => ℓ x = n) ⊆
          (univ.filter fun x => exp (-((n:ℝ)+2)) ≤ p x) := by
        intro x hx
        have hn := (mem_filter.mp hx).2
        have hP : P x (ℓ x) := Nat.find_spec (hex x)
        rw [hn] at hP
        exact mem_filter.mpr ⟨mem_univ _, hP.resolve_right h⟩
      have hl := hwidth (n+2) (by omega) (by omega)
      rw [Nat.cast_add, Nat.cast_ofNat] at hl
      apply le_trans ((Nat.cast_le.mpr (card_le_card hs)).trans hl)
      apply mul_le_mul_of_nonneg_left _ hw
      apply exp_le_exp.mpr
      nlinarith only [mul_nonneg hv (show 0 ≤ (n:ℝ) by positivity)]

theorem geom_small (q : ℕ) {r ε : ℝ} (hr : 0 ≤ r) (he : ε ≤ 1) (hle : r ≤ ε/8) :
    (∑ i ∈ range q, r^(i+1)) ≤ ε / 4 := by
  have hsum : (∑ i ∈ range q, r^i) ≤ 2 := by
    have ha := geom_sum_mul r q
    have hh : 0 ≤ ∑ i ∈ range q, r^i := sum_nonneg fun i _ => pow_nonneg hr _
    nlinarith only [ha, pow_nonneg hr q,
      mul_nonneg hh (show 0 ≤ 1/2-r by linarith)]
  simp_rw [pow_succ]
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right hsum hr).trans (by linarith)

theorem one_layer_budget {ε v W : ℝ} (n m : ℕ) (hw : 0 ≤ W) (hm : 4*v ≤ (m:ℝ)*(ε^3/16))
    {D Y : ℝ} (hd : D ≤ W * exp (2*v*((n:ℝ)+1))) (hy : 0 ≤ Y) :
    D * (Y * (2 * exp (-(m:ℝ)*(ε^3/16)*((n:ℝ)+1))))
      ≤ (Y * (2*W)) * (exp (-2*v))^(n+1) := by
  refine le_trans (mul_le_mul_of_nonneg_right hd (by positivity)) ?_
  rw [show W * exp (2*v*((n:ℝ)+1)) * (Y * (2 * exp (-(m:ℝ)*(ε^3/16)*((n:ℝ)+1)))) =
    (Y * (2*W)) * (exp (2*v*((n:ℝ)+1)) * exp (-(m:ℝ)*(ε^3/16)*((n:ℝ)+1))) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.exp_add, ← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ (n:ℝ)+1 by positivity)]

theorem first_layer_tail {f : Ω → ℝ} {p ε : ℝ} (m : ℕ) (h : Bernoulli f p)
    (he : 0 ≤ ε) (he' : ε ≤ 1) :
    errors m f p ε ≤ (Fintype.card Ω:ℝ)^m * (2 * exp (-(m:ℝ) * (ε^3/16))) := by
  refine le_trans (centered_tail m (fun i => f i - p) h.bounded h.center_sum he he') ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  have hh : ε^3 ≤ 2*ε^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right he' (sq_nonneg ε), sq_nonneg ε]
  nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (m:ℝ) by positivity)]

/-- Expected errors over the *whole* point space, multiplied by the number of
ordered samples. Concretely, the hypotheses are met for m ≥ 64v/ε^3,
q ≥ 1 and sufficiently large v, provided every width bound holds. -/
theorem error_budget (f : Ξ → Ω → ℝ) (p : Ξ → ℝ)
    (h : ∀ x, Bernoulli (f x) (p x))
    {m q : ℕ} {ε v W : ℝ} (hq : 1 ≤ q) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hv : 0 ≤ v) (hw : 0 ≤ W) (hle : exp (-2*v) ≤ ε/8)
    (hm : 4*v ≤ (m:ℝ)*(ε^3/16))
    (hwidth : ∀ s : ℕ, 1 ≤ s → s ≤ q →
      (↑(univ.filter fun x => exp (-(s:ℝ)) ≤ p x).card : ℝ) ≤ W * exp (v*s))
    (htotal : (Fintype.card Ξ:ℝ) ≤ W * exp (v*q)) :
    ∑ x, errors m (f x) (p x) ε ≤ (Fintype.card Ω:ℝ)^m * (ε*W/2) := by
  obtain ⟨ℓ, hb, hp, hwid⟩ := layers p hq hv hw hwidth htotal
  have hmap : ∀ x ∈ (univ : Finset Ξ), ℓ x ∈ range q := fun x _ => mem_range.mpr (hb x)
  rw [← sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ n ∈ range q, ((Fintype.card Ω:ℝ)^m * (2*W)) * (exp (-2*v))^(n+1) := by
      refine sum_le_sum fun n _ => ?_
      apply le_trans _ (one_layer_budget n m hw hm (hwid n) (by positivity))
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun x hx => ?_
      rw [← (mem_filter.mp hx).2]
      rcases hp x with h0|hs
      · simpa only [h0, Nat.cast_zero, zero_add, mul_one] using first_layer_tail m (h x) he he'
      · exact stratified_tail m (h x) he he' (by positivity) hs
    _ ≤ _ := by
      rw [← mul_sum]
      apply le_trans (mul_le_mul_of_nonneg_left
        (geom_small q (exp_pos _).le he' hle) (by positivity))
      exact le_of_eq (by ring)

/-- Absolute number of badly approximated points for one tuple. -/
def bad (f : Ξ → Ω → ℝ) (p : Ξ → ℝ) (ε : ℝ) {m : ℕ} (t : Fin m → Ω) : ℝ :=
  ∑ x, if (m:ℝ)*ε < |∑ i, (f x (t i)-p x)| then (1:ℝ) else 0

/-- Finite Markov with non-strict conclusion and arbitrary real threshold. -/
theorem half_good {X : Type*} [Fintype X] (g : X → ℝ) (hg : ∀ x, 0 ≤ g x)
    {A : ℝ} (ha : 0 < A) (hs : ∑ x, g x ≤ (Fintype.card X : ℝ) * (A/2)) :
    Fintype.card X ≤ 2 * (univ.filter fun x => g x ≤ A).card := by
  let B := univ.filter fun x => ¬g x ≤ A
  have hb : (B.card:ℝ) * A ≤ ∑ x, g x := by
    rw [← nsmul_eq_mul, ← sum_const, show B = univ.filter (fun x => ¬g x ≤ A) from rfl, sum_filter]
    refine sum_le_sum fun x _ => ?_
    split
    · rename_i h; linarith
    · exact hg x
  have hh : (2:ℝ) * B.card ≤ Fintype.card X := by
    apply le_of_mul_le_mul_right _ ha
    nlinarith only [hb, hs]
  have hn : 2 * B.card ≤ Fintype.card X := by exact_mod_cast hh
  have hc : (univ.filter fun x => g x ≤ A).card + B.card = Fintype.card X :=
    (card_filter_add_card_filter_not (s := univ) (fun x => g x ≤ A)).trans card_univ
  omega

/-- Sparse smoothing: at least half the actual tuples have at most εW
bad points on the entire space Ξ. Different points may be fully correlated. -/
theorem good_tuples (f : Ξ → Ω → ℝ) (p : Ξ → ℝ)
    (h : ∀ x, Bernoulli (f x) (p x))
    {m q : ℕ} {ε v W : ℝ} (hq : 1 ≤ q) (he : 0 < ε) (he' : ε ≤ 1)
    (hv : 0 ≤ v) (hw : 0 < W) (hle : exp (-2*v) ≤ ε/8)
    (hm : 4*v ≤ (m:ℝ)*(ε^3/16))
    (hwidth : ∀ s : ℕ, 1 ≤ s → s ≤ q →
      (↑(univ.filter fun x => exp (-(s:ℝ)) ≤ p x).card : ℝ) ≤ W * exp (v*s))
    (htotal : (Fintype.card Ξ:ℝ) ≤ W * exp (v*q)) :
    Fintype.card Ω ^ m ≤ 2 * (univ.filter fun t : Fin m → Ω => bad f p ε t ≤ ε*W).card := by
  have havg : ∑ t : Fin m → Ω, bad f p ε t ≤ (Fintype.card (Fin m → Ω) : ℝ)*(ε*W/2) := by
    unfold bad
    rw [sum_comm, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    exact error_budget f p h hq he.le he' hv hw.le hle hm hwidth htotal
  have hnn : ∀ t : Fin m → Ω, 0 ≤ bad f p ε t := by
    intro t; unfold bad
    refine sum_nonneg fun x _ => ?_
    split <;> norm_num
  have hh := half_good _ hnn (mul_pos he hw) havg
  rwa [Fintype.card_fun, Fintype.card_fin] at hh

/-- Terminal regime. No layer-width hypothesis beyond the global cost. -/
theorem terminal_good_tuples (f : Ξ → Ω → ℝ) (p : Ξ → ℝ)
    (h : ∀ x, Bernoulli (f x) (p x))
    {m : ℕ} {ε v W : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hv : 0 ≤ v) (hw : 0 < W) (hle : exp (-2*v) ≤ ε/8)
    (hm : 4*v ≤ (m:ℝ)*(ε^3/16))
    (htotal : (Fintype.card Ξ:ℝ) ≤ W * exp v) :
    Fintype.card Ω ^ m ≤ 2 * (univ.filter fun t : Fin m → Ω => bad f p ε t ≤ ε*W).card := by
  refine good_tuples f p h (q := 1) le_rfl he he' hv hw hle hm ?_ ?_
  · intro s hs hs'
    rw [show s = 1 by omega, Nat.cast_one, mul_one]
    exact (Nat.cast_le.mpr (card_le_univ _)).trans htotal
  · simpa

/-- Subsets of the sampling type, e.g. {y ∈ W₂ | x-y ∈ S}, provide
the Bernoulli data used above. -/
theorem indicator_data [DecidableEq Ω] [Nonempty Ω] (A : Finset Ω) :
    Bernoulli (fun y => if y ∈ A then 1 else 0)
      ((A.card:ℝ) / (Fintype.card Ω:ℝ)) := by
  have hn : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  refine ⟨?_, by positivity, ?_, ?_⟩
  · intro i; split <;> simp
  · rw [div_le_one hn]
    exact_mod_cast card_le_univ _
  · rw [mul_div_cancel₀ _ hn.ne']
    simp

omit [Fintype Ω] in
/-- The unnormalized error predicate is exactly the usual empirical one. -/
theorem empirical_error_iff {m : ℕ} (hm : 0 < m) (t : Fin m → Ω)
    (f : Ω → ℝ) (p ε : ℝ) :
    (m:ℝ) * ε < |∑ i, (f (t i)-p)| ↔
      ε < |(∑ i, f (t i)) / (m:ℝ) - p| := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    div_sub' hm'.ne', abs_div, abs_of_pos hm', lt_div_iff₀ hm']
  rw [mul_comm ε]

end Erdos160.Sampling

#print axioms Erdos160.Sampling.stratified_tail
#print axioms Erdos160.Sampling.good_tuples
#print axioms Erdos160.Sampling.terminal_good_tuples
#print axioms Erdos160.Sampling.indicator_data
#print axioms Erdos160.Sampling.empirical_error_iff
