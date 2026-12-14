module

public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

/-!
# Empirical smoothing: selection and compensated shifts

This is the deterministic, finite part of §6 in the proof audit. Given a set
of good sample tuples and a buffer domain, we produce a common fibre and
prove the loss along any admissible chain of differences of its shifts.
The sampling-tail estimates and the construction of the buffer are separate.
-/

@[expose] public section

noncomputable section

namespace Erdos160.Compensated

open Finset

variable {G : Type*} [AddCommGroup G] {m : ℕ}

/-- Subtract one common centre from every coordinate of a sample tuple. -/
def removeCentre (Z : Fin m → G) (t : G) : Fin m → G := fun i => Z i - t

/-- The diagonal translate map has a large fibre, and its projections onto
the shifts are injective. The exact counting statement avoids all division. -/
theorem common_fibre (D D₀ : Finset G) (good : Finset (Fin m → G))
    (hD : D.Nonempty)
    (hstay : ∀ Y ∈ good, ∀ t ∈ D₀, ∀ i, Y i + t ∈ D) :
    ∃ (Z : Fin m → G) (X : Finset G), X ⊆ D₀ ∧
      (∀ t ∈ X, removeCentre Z t ∈ good) ∧
      good.card * D₀.card ≤ X.card * D.card ^ m := by
  classical
  let src := good ×ˢ D₀
  let dst := Fintype.piFinset (fun _ : Fin m => D)
  let f : (Fin m → G) × G → (Fin m → G) := fun y i => y.1 i + y.2
  have hf : ∀ x ∈ src, f x ∈ dst := by
    intro x hx
    obtain ⟨hY, ht⟩ := mem_product.mp hx
    exact Fintype.mem_piFinset.mpr (hstay _ hY _ ht)
  have hd : dst.Nonempty := by
    obtain ⟨d,hd⟩ := hD
    exact ⟨fun _ => d, Fintype.mem_piFinset.mpr (fun _ => hd)⟩
  have hn : dst.card • src.card ≤ ∑ _x ∈ src, dst.card := by
    simp [mul_comm]
  obtain ⟨Z, _, hZ⟩ := exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum hf hd hn
  let fib := src.filter fun x => f x = Z
  let X := fib.image Prod.snd
  have hmem : ∀ x ∈ fib, x.2 ∈ D₀ ∧ removeCentre Z x.2 = x.1 := by
    intro x hx
    obtain ⟨hx', hz⟩ := mem_filter.mp hx
    refine ⟨(mem_product.mp hx').2, ?_⟩
    funext i
    exact sub_eq_of_eq_add (congrFun hz.symm i)
  have hinj : Set.InjOn (fun x : (Fin m → G) × G => x.2) (↑fib : Set ((Fin m → G) × G)) := by
    intro x hx y hy hxy
    change x.2 = y.2 at hxy
    exact Prod.ext (by rw [← (hmem x hx).2, ← (hmem y hy).2, hxy]) hxy
  refine ⟨Z, X, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact (hmem x hx).1
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    rw [(hmem x hx).2]
    exact (mem_product.mp (mem_filter.mp hx).1).1
  · have hc : src.card ≤ fib.card * dst.card := by
      simpa only [sum_const, smul_eq_mul] using hZ
    have hc' : X.card = fib.card := card_image_of_injOn hinj
    rw [hc', ← Fintype.card_piFinset_const D m, ← card_product]
    exact hc

/-- Empirical mean of the function on differences from the sample. -/
def empirical (f : G → ℝ) (Y : Fin m → G) (x : G) : ℝ :=
  (∑ i, f (x - Y i)) / (m : ℝ)

theorem empirical_unit (f : G → ℝ) (hf : ∀ z, f z ∈ Set.Icc (0:ℝ) 1)
    (Y : Fin m → G) (x : G) : empirical f Y x ∈ Set.Icc (0:ℝ) 1 := by
  unfold empirical
  rw [Set.mem_Icc]
  constructor
  · exact div_nonneg (sum_nonneg (fun _ _ => (hf _).1)) (Nat.cast_nonneg _)
  · by_cases hm : m = 0
    · simp [hm]
    rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hm : 0 < (m:ℝ))]
    calc
      _ ≤ ∑ _i : Fin m, (1:ℝ) := sum_le_sum fun _ _ => (hf _).2
      _ = (m:ℝ) := by simp

/-- The compensating difference has this sign for samples Z-t and Z-t'. -/
theorem empirical_compensate (f : G → ℝ) (Z : Fin m → G) (x t t' : G) :
    empirical f (removeCentre Z t) x =
      empirical f (removeCentre Z t') (x + (t-t')) := by
  unfold empirical removeCentre
  congr 1
  apply sum_congr rfl
  intro i _
  congr 1
  abel

/-- Good tuples are judged on H, not just on the unshifted test set. -/
def GoodOn (H : Finset G) (p f : G → ℝ) (ε : ℝ) (W : Finset G)
    (Y : Fin m → G) : Prop :=
  ((H.filter fun x => ε < |p x - empirical f Y x|).card : ℝ) ≤ ε * W.card

/-- An exceptional set controlled on H costs the same on every translate
of W contained in H, by injectivity of translation. -/
theorem translated_error (H W : Finset G) (p f : G → ℝ)
    (hf : ∀ z, f z ∈ Set.Icc (0:ℝ) 1) (hp : ∀ z, p z ∈ Set.Icc (0:ℝ) 1)
    {ε : ℝ} (he : 0 ≤ ε) {Y : Fin m → G} (hgood : GoodOn H p f ε W Y)
    {a : G} (ha : ∀ x ∈ W, x + a ∈ H) :
    ∑ x ∈ W, |p (x+a) - empirical f Y (x+a)| ≤ 2*ε*W.card := by
  let bad (x : G) := ε < |p x - empirical f Y x|
  have hcard : (W.filter fun x => bad (x+a)).card ≤ (H.filter bad).card := by
    apply card_le_card_of_injOn (fun x => x+a)
    · intro x hx
      obtain ⟨hx', hx''⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨ha x hx', hx''⟩
    · intro x _ y _ hxy
      exact add_right_cancel hxy
  have hb : ((W.filter fun x => bad (x+a)).card : ℝ) ≤ ε * W.card :=
    le_trans (by exact_mod_cast hcard : ((W.filter fun x => bad (x+a)).card : ℝ) ≤
      ((H.filter bad).card : ℝ)) hgood
  calc
    _ ≤ ∑ x ∈ W, (ε + if bad (x+a) then (1:ℝ) else 0) := by
      apply sum_le_sum
      intro x _
      split
      · obtain ⟨h₁,h₂⟩ := hp (x+a)
        obtain ⟨h₃,h₄⟩ := empirical_unit f hf Y (x+a)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rename_i h
        rw [add_zero]
        exact le_of_not_gt h
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_boole]
      linarith only [hb]

/-- One step from an arbitrary allowed translate. The two good tuples
need not have the same exceptional set. -/
theorem one_shift (H W : Finset G) (p f : G → ℝ)
    (hf : ∀ z, f z ∈ Set.Icc (0:ℝ) 1) (hp : ∀ z, p z ∈ Set.Icc (0:ℝ) 1)
    {ε : ℝ} (he : 0 ≤ ε) {Z : Fin m → G} {t t' a b : G}
    (ht : GoodOn H p f ε W (removeCentre Z t))
    (ht' : GoodOn H p f ε W (removeCentre Z t'))
    (hab : b = a + (t-t'))
    (ha : ∀ x ∈ W, x + a ∈ H) (hb : ∀ x ∈ W, x + b ∈ H) :
    (∑ x ∈ W, p (x+a)) - 4*ε*W.card ≤ ∑ x ∈ W, p (x+b) := by
  have h₁ := translated_error H W p f hf hp he ht ha
  have h₂ := translated_error H W p f hf hp he ht' hb
  have hsum : (∑ x ∈ W, p (x+a)) - ∑ x ∈ W, p (x+b) ≤
      (∑ x ∈ W, |p (x+a) - empirical f (removeCentre Z t) (x+a)|) +
      (∑ x ∈ W, |p (x+b) - empirical f (removeCentre Z t') (x+b)|) := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    have hid : empirical f (removeCentre Z t) (x+a) =
        empirical f (removeCentre Z t') (x+b) := by
      rw [empirical_compensate f Z (x+a) t t', hab, add_assoc]
    rw [hid]
    linarith only [le_abs_self (p (x+a) - empirical f (removeCentre Z t') (x+b)),
      neg_le_abs (p (x+b) - empirical f (removeCentre Z t') (x+b))]
  linarith only [h₁,h₂,hsum]

/-- Every length-k chain of compensated shifts loses at most 4*k*ε
from the average success probability. -/
theorem shift_chain (H W X : Finset G) (p f : G → ℝ)
    (hf : ∀ z, f z ∈ Set.Icc (0:ℝ) 1) (hp : ∀ z, p z ∈ Set.Icc (0:ℝ) 1)
    {ε : ℝ} (he : 0 ≤ ε) {Z : Fin m → G}
    (hgood : ∀ t ∈ X, GoodOn H p f ε W (removeCentre Z t))
    (path : ℕ → G) (k : ℕ) (hstart : path 0 = 0)
    (hstep : ∀ i < k, ∃ t ∈ X, ∃ t' ∈ X, path (i+1) = path i + (t-t'))
    (hstay : ∀ i ≤ k, ∀ x ∈ W, x + path i ∈ H) :
    (∑ x ∈ W, p x) - 4*(k:ℝ)*ε*W.card ≤ ∑ x ∈ W, p (x+path k) := by
  induction k with
  | zero => simp [hstart]
  | succ k ih =>
    obtain ⟨t,ht,t',ht',heq⟩ := hstep k (Nat.lt_succ_self _)
    have hpre := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
      (fun i hi => hstay i (Nat.le_succ_of_le hi))
    have hadd := one_shift H W p f hf hp he (hgood t ht) (hgood t' ht') heq
      (hstay k (Nat.le_succ _)) (hstay _ le_rfl)
    rw [Nat.cast_succ]
    linarith only [hpre,hadd]

/-- Main finite smoothing statement. The two inputs about the samples are
the goodness test on H and the cardinality guarantee from sampling.
No probabilistic assertion about adaptive shifts is assumed. -/
theorem finite_smoothing (D D₀ H W W₂ : Finset G) (good : Finset (Fin m → G))
    (hD : D.Nonempty) (hW₂ : W₂.Nonempty) (hD₀ : D₀.Nonempty)
    (p f : G → ℝ) (hf : ∀ z, f z ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ z, p z ∈ Set.Icc (0:ℝ) 1)
    {ε δ : ℝ} (he : 0 ≤ ε) (hsuccess : (1-δ)*W.card ≤ ∑ x ∈ W, p x)
    (hgood : ∀ Y ∈ good, GoodOn H p f ε W Y)
    (hcount : W₂.card^m ≤ 2 * good.card)
    (hstay : ∀ Y ∈ good, ∀ t ∈ D₀, ∀ i, Y i + t ∈ D) :
    ∃ X : Finset G, X ⊆ D₀ ∧ X.Nonempty ∧
      W₂.card^m * D₀.card ≤ 2 * X.card * D.card^m ∧
      ∀ path : ℕ → G, path 0 = 0 →
        (∀ i < 10, ∃ t ∈ X, ∃ t' ∈ X, path (i+1) = path i + (t-t')) →
        (∀ i ≤ 10, ∀ x ∈ W, x + path i ∈ H) →
        (1-δ-40*ε)*W.card ≤ ∑ x ∈ W, p (x+path 10) := by
  obtain ⟨Z,X,hsub,hX,hcard⟩ := common_fibre D D₀ good hD hstay
  have hc : W₂.card^m * D₀.card ≤ 2 * X.card * D.card^m := by
    calc
      _ ≤ 2 * good.card * D₀.card := Nat.mul_le_mul_right _ hcount
      _ = 2 * (good.card * D₀.card) := by ring
      _ ≤ 2 * (X.card * D.card^m) := Nat.mul_le_mul_left _ hcard
      _ = _ := by ring
  have hpos : 0 < W₂.card^m * D₀.card :=
    Nat.mul_pos (pow_pos (card_pos.mpr hW₂) _) (card_pos.mpr hD₀)
  have hXpos : X.Nonempty := by
    apply card_pos.mp
    by_contra! h
    have hz : X.card = 0 := by omega
    rw [hz, mul_zero, zero_mul] at hc
    exact (not_lt_of_ge hc) hpos
  refine ⟨X,hsub,hXpos,hc,?_⟩
  intro path hzero hstep hbuf
  have h := shift_chain H W X p f hf hp he (Z := Z)
    (fun t ht => hgood _ (hX t ht)) path 10 hzero hstep hbuf
  norm_num at h
  linarith only [h,hsuccess]

end Erdos160.Compensated

#print axioms Erdos160.Compensated.finite_smoothing

