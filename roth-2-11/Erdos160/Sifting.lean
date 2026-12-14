module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-!
# Finite common-shift sifting

Both variants of §2 of the multilevel Roth argument. The two existential
statements are separate; they need not hold on the same pair of subsets.
All sums are unnormalised. Every outcome is a tuple of q common shifts.
-/

@[expose] public section

noncomputable section

namespace Erdos160.Sifting

open Finset

/-- A weighted three-cost inequality, avoiding division by zero for tuples
for which one or both retained sets are empty. -/
theorem weighted_selection {Ω : Type*} [Fintype Ω] (u v z : Ω → ℝ)
    (hu : ∀ t, 0 ≤ u t) (hv : ∀ t, 0 ≤ v t) (hz : ∀ t, 0 ≤ z t)
    {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hw : 0 < ∑ t, u t * v t)
    (h₁ : a * (∑ t, v t) ≤ ∑ t, u t * v t)
    (h₂ : b * (∑ t, u t) ≤ ∑ t, u t * v t)
    (hz' : (∑ t, z t) ≤ δ * ∑ t, u t * v t) :
    ∃ t, a / 4 ≤ u t ∧ b / 4 ≤ v t ∧ z t ≤ 4 * δ * (u t * v t) := by
  have havg : (∑ t, (δ * (a * v t) + δ * (b * u t) + z t)) <
      ∑ t, 4 * δ * (u t * v t) := by
    simp only [sum_add_distrib, ← mul_sum]
    linarith only [mul_pos hδ hw, mul_le_mul_of_nonneg_left h₁ hδ.le,
      mul_le_mul_of_nonneg_left h₂ hδ.le, hz']
  obtain ⟨t, _, ht⟩ := exists_lt_of_sum_lt havg
  have p := mul_nonneg hδ.le (mul_nonneg ha.le (hv t))
  have r := mul_nonneg hδ.le (mul_nonneg hb.le (hu t))
  refine ⟨t, ?_, ?_, ?_⟩
  · have h : δ * (a * v t) < δ * ((4 * u t) * v t) := by
      linarith only [ht, r, hz t]
    have := lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_left h hδ.le) (hv t)
    linarith only [this]
  · have h : δ * (b * u t) < δ * ((4 * v t) * u t) := by
      linarith only [ht, p, hz t]
    have := lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_left h hδ.le) (hu t)
    linarith only [this]
  · linarith only [ht, p, r]

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Shifts s such that x belongs to s+A. -/
def shifts (A : Finset G) (x : G) : Finset G := A.image (x - ·)

theorem mem_shifts {A : Finset G} {x s : G} :
    s ∈ shifts A x ↔ x - s ∈ A := by
  simp only [shifts, mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨x - s, h, sub_sub_cancel x s⟩

@[simp] theorem card_shifts (A : Finset G) (x : G) :
    (shifts A x).card = A.card :=
  card_image_of_injective A (fun _ _ h => sub_right_inj.mp h)

/-- `a = |A|/|B|` gives `φ(x-y) = |B|·|(x-A)∩(y-A)|/|A|²`. -/
def phi (A : Finset G) (a : ℝ) (x y : G) : ℝ :=
  ((shifts A x ∩ shifts A y).card : ℝ) / (a * A.card)

theorem phi_nonneg (A : Finset G) {a : ℝ} (ha : 0 < a) (x y : G) :
    0 ≤ phi A a x y := by unfold phi; positivity

variable {q : ℕ}

/-- The intersection of U with all q translates corresponding to the tuple t. -/
def kept (A U : Finset G) (t : Fin q → G) : Finset G :=
  U.filter (fun x => t ∈ Fintype.piFinset (fun _ => shifts A x))

theorem mem_kept {A U : Finset G} {x : G} {t : Fin q → G} :
    x ∈ kept A U t ↔ x ∈ U ∧ ∀ i, x - t i ∈ A := by
  simp only [kept, mem_filter, Fintype.mem_piFinset, mem_shifts]

theorem kept_subset (A U : Finset G) (t : Fin q → G) :
    kept A U t ⊆ U := filter_subset _ _

variable [Fintype G]

/-- Exact first moment of retained cardinalities (summed over all outcomes). -/
theorem sum_kept (A U : Finset G) (q : ℕ) :
    (∑ t : Fin q → G, ((kept A U t).card : ℝ)) = (U.card : ℝ) * (A.card : ℝ)^q := by
  simp only [kept, ← sum_boole]
  rw [sum_comm]
  simp only [sum_ite_mem, univ_inter]
  simp

/-- Exact weighted pair moment on the same q shifts for both sides. -/
theorem sum_pair (A U V : Finset G) (q : ℕ) (g : G → G → ℝ) :
    (∑ t : Fin q → G, ∑ x ∈ kept A U t, ∑ y ∈ kept A V t, g x y) =
      ∑ x ∈ U, ∑ y ∈ V, ((shifts A x ∩ shifts A y).card : ℝ)^q * g x y := by
  let T (x : G) := Fintype.piFinset (fun _ : Fin q => shifts A x)
  have heq (t : Fin q → G) : (∑ x ∈ kept A U t, ∑ y ∈ kept A V t, g x y) =
      ∑ x ∈ U, ∑ y ∈ V, if t ∈ T x ∩ T y then g x y else 0 := by
    rw [kept, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : t ∈ T x
    · simp only [kept, T, sum_filter, mem_inter, show t ∈ Fintype.piFinset
          (fun _ => shifts A x) from h, true_and, if_true]
    · simp only [T] at h
      simp only [T, mem_inter, h, false_and, if_false, sum_const_zero]
  simp_rw [heq]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have hi : T x ∩ T y =
      Fintype.piFinset (fun _ : Fin q => shifts A x ∩ shifts A y) := by
    ext t
    simp only [T, mem_inter, Fintype.mem_piFinset, forall_and]
  rw [sum_ite_mem, univ_inter, hi, sum_const, Fintype.card_piFinset]
  simp


theorem sum_pair_normalized {A : Finset G} (hA : A.Nonempty)
    {a : ℝ} (ha : 0 < a) (U V : Finset G) (q : ℕ) (g : G → G → ℝ) :
    (∑ t : Fin q → G, ∑ x ∈ kept A U t, ∑ y ∈ kept A V t, g x y) =
      (a * A.card)^q * ∑ x ∈ U, ∑ y ∈ V, (phi A a x y)^q * g x y := by
  have hA' : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
  rw [sum_pair]
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← mul_assoc, ← mul_pow, phi, mul_div_cancel₀ _ (mul_pos ha hA').ne']

/-- The good rectangle selected by the weighted argument for general loss g.
The moment inequality uses an arbitrary specified lower bound M for the q-mean. -/
theorem sift_loss {A U V : Finset G} (hA : A.Nonempty) (hU : U.Nonempty) (hV : V.Nonempty)
    {a M δ : ℝ} (ha : 0 < a) (hM : 1 ≤ M) (hδ : 0 < δ)
    (hmoment : (U.card : ℝ) * V.card * M^q ≤ ∑ x ∈ U, ∑ y ∈ V, (phi A a x y)^q)
    (g : G → G → ℝ) (hg : ∀ x y, 0 ≤ g x y)
    (hcost : ∀ x ∈ U, ∀ y ∈ V, (phi A a x y)^q * g x y ≤ δ * M^q) :
    ∃ t : Fin q → G,
      a^q / 4 * U.card ≤ ((kept A U t).card : ℝ) ∧
      a^q / 4 * V.card ≤ ((kept A V t).card : ℝ) ∧
      (∑ x ∈ kept A U t, ∑ y ∈ kept A V t, g x y) ≤
        4 * δ * (((kept A U t).card : ℝ) * (kept A V t).card) := by
  have pA : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
  have pU : (0 : ℝ) < U.card := by exact_mod_cast card_pos.mpr hU
  have pV : (0 : ℝ) < V.card := by exact_mod_cast card_pos.mpr hV
  let u := fun t : Fin q → G => ((kept A U t).card : ℝ)
  let v := fun t : Fin q → G => ((kept A V t).card : ℝ)
  let z := fun t : Fin q → G => ∑ x ∈ kept A U t, ∑ y ∈ kept A V t, g x y
  let W := ∑ t, u t * v t
  let K := (a * A.card)^q * ((U.card : ℝ) * V.card)
  have heq : W = (a * A.card)^q * ∑ x ∈ U, ∑ y ∈ V, (phi A a x y)^q := by
    simpa [W, u, v] using sum_pair_normalized hA ha U V q (fun _ _ => 1)
  have hB : K * M^q ≤ W := by
    rw [heq, show K = _ from rfl, mul_assoc]
    exact mul_le_mul_of_nonneg_left hmoment (by positivity)
  have pK : 0 < K := by unfold K; positivity
  have hk : K ≤ W := (le_mul_of_one_le_right pK.le (one_le_pow₀ hM)).trans hB
  have hu : a^q * U.card * (∑ t, v t) ≤ W := by
    dsimp only [v]
    rw [sum_kept]
    convert hk using 1
    unfold K
    rw [mul_pow]
    ring
  have hv : a^q * V.card * (∑ t, u t) ≤ W := by
    dsimp only [u]
    rw [sum_kept]
    convert hk using 1
    unfold K
    rw [mul_pow]
    ring
  have hz : (∑ t, z t) ≤ δ * W := by
    dsimp only [z]
    rw [sum_pair_normalized hA ha]
    calc
      _ ≤ (a * A.card)^q * (∑ _x ∈ U, ∑ _y ∈ V, δ * M^q) :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum (fun x hx => sum_le_sum (hcost x hx))) (by positivity)
      _ = δ * (K * M^q) := by simp only [sum_const, nsmul_eq_mul, K]; ring
      _ ≤ δ * W := mul_le_mul_of_nonneg_left hB hδ.le
  obtain ⟨t, h₁, h₂, h₃⟩ := weighted_selection u v z
      (fun t => by unfold u; positivity) (fun t => by unfold v; positivity)
      (fun t => sum_nonneg fun x _ => sum_nonneg fun y _ => hg x y)
      (by positivity : 0 < a^q * U.card) (by positivity : 0 < a^q * V.card)
      hδ (pK.trans_le hk) hu hv hz
  exact ⟨t, by simpa only [div_mul_eq_mul_div] using h₁,
    by simpa only [div_mul_eq_mul_div] using h₂, h₃⟩


/-- The selected subsets are nonempty; inequalities are cross-multiplied. -/
def LargePair (a : ℝ) (q : ℕ) (U V P Q : Finset G) : Prop :=
  P ⊆ U ∧ Q ⊆ V ∧ P.Nonempty ∧ Q.Nonempty ∧
  a^q / 4 * U.card ≤ (P.card : ℝ) ∧ a^q / 4 * V.card ≤ (Q.card : ℝ)

omit [Fintype G] in
theorem large_kept {A U V : Finset G} (hU : U.Nonempty) (hV : V.Nonempty)
    {a : ℝ} (ha : 0 < a) {t : Fin q → G}
    (hu : a^q / 4 * U.card ≤ ((kept A U t).card : ℝ))
    (hv : a^q / 4 * V.card ≤ ((kept A V t).card : ℝ)) :
    LargePair a q U V (kept A U t) (kept A V t) := by
  have pU : (0 : ℝ) < U.card := by exact_mod_cast card_pos.mpr hU
  have pV : (0 : ℝ) < V.card := by exact_mod_cast card_pos.mpr hV
  refine ⟨kept_subset .., kept_subset .., card_pos.mp ?_, card_pos.mp ?_, hu, hv⟩
  · have := lt_of_lt_of_le (by positivity) hu
    exact_mod_cast this
  · have := lt_of_lt_of_le (by positivity) hv
    exact_mod_cast this

/-- Sifting I. At most a fraction `4 * (1 - ε)^q` of retained pairs
have correlation below the specified threshold `(1 - ε) * M`. -/
theorem sift_bad {A U V : Finset G} (hA : A.Nonempty) (hU : U.Nonempty)
    (hV : V.Nonempty) {a M ε : ℝ} (ha : 0 < a) (hM : 1 ≤ M)
    (_hε : 0 < ε) (hε' : ε < 1)
    (hmoment : (U.card : ℝ) * V.card * M^q ≤ ∑ x ∈ U, ∑ y ∈ V, (phi A a x y)^q) :
    ∃ P Q, LargePair a q U V P Q ∧
      (((P ×ˢ Q).filter fun z => phi A a z.1 z.2 < (1 - ε) * M).card : ℝ)
        ≤ 4 * (1 - ε)^q * ((P.card : ℝ) * Q.card) := by
  let g := fun x y => if phi A a x y < (1 - ε) * M then (1 : ℝ) else 0
  have hp : 0 < 1 - ε := sub_pos.mpr hε'
  have hg (x y : G) : 0 ≤ g x y := by unfold g; split <;> simp
  have hc : ∀ x ∈ U, ∀ y ∈ V, (phi A a x y)^q * g x y ≤ (1 - ε)^q * M^q := by
    intro x _ y _
    have pM : 0 < M := lt_of_lt_of_le zero_lt_one hM
    unfold g
    split
    · next h =>
      rw [mul_one, ← mul_pow]
      exact pow_le_pow_left₀ (phi_nonneg A ha x y) h.le q
    · rw [mul_zero]; positivity
  obtain ⟨t, hu, hv, hl⟩ := sift_loss hA hU hV ha hM (pow_pos hp q) hmoment g hg hc
  refine ⟨kept A U t, kept A V t, large_kept hU hV ha hu hv, ?_⟩
  rw [← sum_boole, sum_product]
  exact hl

/-- A telescoping proof of the deficit bound, avoiding calculus. -/
theorem deficit_telescope {M t : ℝ} (ht : 0 ≤ t) (htM : t ≤ M) (q : ℕ) :
    (q : ℝ) * (M - t) * t^q ≤ M^(q+1) - t^(q+1) := by
  induction q with
  | zero => simpa using sub_nonneg.mpr htM
  | succ q ih =>
    have h₁ := mul_le_mul_of_nonneg_right ih ht
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht htM (q+1)) (sub_nonneg.mpr htM)
    push_cast
    simp only [pow_succ] at h₁ h₂ ⊢
    linarith only [h₁, h₂]

theorem deficit_loss {M t : ℝ} (ht : 0 ≤ t) (hM : 0 ≤ M) (hq : 0 < q) :
    t^q * max (M - t) 0 ≤ (M / q) * M^q := by
  have pq : (0 : ℝ) < q := by exact_mod_cast hq
  by_cases htM : t ≤ M
  · rw [max_eq_left (sub_nonneg.mpr htM), div_mul_eq_mul_div, le_div_iff₀ pq]
    have h := deficit_telescope ht htM q
    rw [pow_succ M] at h
    linarith only [h, pow_nonneg ht (q+1)]
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge htM)), mul_zero]
    positivity

/-- Sifting II. Average correlation on a (possibly different) retained pair
is at least `(1 - 4/q) * M`. -/
theorem sift_mean {A U V : Finset G} (hA : A.Nonempty) (hU : U.Nonempty)
    (hV : V.Nonempty) {a M : ℝ} (ha : 0 < a) (hM : 1 ≤ M) (hq : 0 < q)
    (hmoment : (U.card : ℝ) * V.card * M^q ≤ ∑ x ∈ U, ∑ y ∈ V, (phi A a x y)^q) :
    ∃ P Q, LargePair a q U V P Q ∧
      (1 - 4 / (q : ℝ)) * M * ((P.card : ℝ) * Q.card) ≤
        ∑ x ∈ P, ∑ y ∈ Q, phi A a x y := by
  let g := fun x y => max (M - phi A a x y) 0
  have pM : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have pq : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨t, hu, hv, hl⟩ := sift_loss hA hU hV ha hM (div_pos pM pq)
      hmoment g (fun _ _ => le_max_right ..)
      (fun x _ y _ => deficit_loss (phi_nonneg A ha x y) pM.le hq)
  let P := kept A U t
  let Q := kept A V t
  refine ⟨P, Q, large_kept hU hV ha hu hv, ?_⟩
  have hl' : (∑ x ∈ P, ∑ y ∈ Q, (M - phi A a x y)) ≤
      4 * (M / q) * ((P.card : ℝ) * Q.card) :=
    le_trans (sum_le_sum (fun x _ => sum_le_sum (fun y _ => le_max_left _ _))) hl
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul] at hl'
  rw [show (1 - 4 / (q : ℝ)) * M = M - 4 * (M / q) by ring]
  linarith only [hl']



/-- Density-normalized indicator with normalized group counting measure. -/
def mu (A : Finset G) (x : G) : ℝ :=
  if x ∈ A then (Fintype.card G : ℝ) / A.card else 0

/-- Dictionary to the normalized autocorrelation used in the paper. -/
theorem phi_eq_autocorrelation {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty)
    (x y : G) :
    phi A ((A.card : ℝ) / B.card) x y =
      ((B.card : ℝ) / Fintype.card G) *
        ((∑ u : G, mu A (x-y+u) * mu A u) / Fintype.card G) := by
  have pA : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
  have pB : (0 : ℝ) < B.card := by exact_mod_cast card_pos.mpr hB
  have pG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have ht : (∑ u : G, mu A (x-y+u) * mu A u) =
      (∑ s : G, if s ∈ shifts A x ∩ shifts A y then
         ((Fintype.card G : ℝ) / A.card)^2 else 0) := by
    symm
    refine Fintype.sum_equiv (Equiv.subLeft y) _ _ ?_
    intro s
    simp only [Equiv.subLeft_apply, sub_add_sub_cancel, mem_inter, mem_shifts, mu, sq]
    by_cases hx : x-s ∈ A <;> by_cases hy : y-s ∈ A <;> simp [hx, hy]
  rw [ht, Fintype.sum_ite_mem, sum_const, nsmul_eq_mul, phi]
  field_simp

omit [Fintype G] in
theorem phi_symm (A : Finset G) (a : ℝ) (x y : G) :
    phi A a x y = phi A a y x := by rw [phi, phi, inter_comm]

omit [Fintype G] in
theorem phi_upper {A : Finset G} (hA : A.Nonempty) {a : ℝ} (ha : 0 < a) (x y : G) :
    phi A a x y ≤ 1 / a := by
  have pA : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
  have hc : ((shifts A x ∩ shifts A y).card : ℝ) ≤ A.card := by
    exact_mod_cast (card_le_card inter_subset_left).trans_eq (card_shifts A x)
  rw [phi, div_le_div_iff₀ (mul_pos ha pA) ha]
  simpa only [one_mul, mul_comm a] using mul_le_mul_of_nonneg_right hc ha.le


/-- The power function lies above its tangent on nonnegative arguments. -/
theorem power_tangent {x M : ℝ} (hx : 0 ≤ x) (hM : 0 ≤ M) (k : ℕ) :
    ((k : ℝ) + 1) * M^k * (x-M) ≤ x^(k+1) - M^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ := mul_le_mul_of_nonneg_left ih hM
    have h₂ : 0 ≤ (x^(k+1)-M^(k+1))*(x-M) := by
      rcases le_total M x with h | h
      · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hM h _)) (sub_nonneg.mpr h)
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hx h _))
          (sub_nonpos.mpr h)
    push_cast
    simp only [pow_succ] at h₁ h₂ ⊢
    linarith only [h₁, h₂]

omit [Fintype G] in
/-- From a lower bound for the mean to the input required by `sift_bad`. -/
theorem moment_of_mean {A U V : Finset G} {a M : ℝ} (ha : 0 < a) (hM : 1 ≤ M)
    (hmean : (U.card : ℝ) * V.card * M ≤ ∑ x ∈ U, ∑ y ∈ V, phi A a x y) (q : ℕ) :
    (U.card : ℝ) * V.card * M^q ≤ ∑ x ∈ U, ∑ y ∈ V, (phi A a x y)^q := by
  have pM : 0 < M := lt_of_lt_of_le zero_lt_one hM
  cases q with
  | zero => simp
  | succ k =>
    have h : (∑ x ∈ U, ∑ y ∈ V, (((k : ℝ)+1) * M^k) * (phi A a x y - M)) ≤
        ∑ x ∈ U, ∑ y ∈ V, ((phi A a x y)^(k+1) - M^(k+1)) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ =>
        power_tangent (phi_nonneg A ha x y) pM.le k
    simp only [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul] at h
    have h' := mul_le_mul_of_nonneg_left hmean (by positivity : 0 ≤ ((k : ℝ)+1) * M^k)
    linarith only [h, h']

/-- Wide-level bridge from §3: use ρ = exp(-s/q), θ = (1-η)b.
Only the retained-neighbour inequality and ρ*θ ≥ 1 are required. -/
theorem sift_level {A U V : Finset G} (hA : A.Nonempty) (hU : U.Nonempty) (hV : V.Nonempty)
    {a ρ θ : ℝ} (ha : 0 < a) (hθ : 0 ≤ θ) (hM : 1 ≤ ρ * θ) (hq : 0 < q)
    (hlevel : ∀ x ∈ U, ρ^q * V.card ≤ ((V.filter fun y => θ ≤ phi A a x y).card : ℝ)) :
    ∃ P Q, LargePair a q U V P Q ∧
      (1 - 4 / (q : ℝ)) * (ρ * θ) * ((P.card : ℝ) * Q.card) ≤
        ∑ x ∈ P, ∑ y ∈ Q, phi A a x y := by
  apply sift_mean hA hU hV ha hM hq
  calc
    _ = ∑ _x ∈ U, ρ^q * V.card * θ^q := by rw [sum_const, nsmul_eq_mul, mul_pow]; ring
    _ ≤ _ := by
      refine sum_le_sum fun x hx => ?_
      let W := V.filter (fun y => θ ≤ phi A a x y)
      have hW : W ⊆ V := filter_subset ..
      calc
        _ ≤ (W.card : ℝ) * θ^q :=
          mul_le_mul_of_nonneg_right (hlevel x hx) (pow_nonneg hθ _)
        _ = ∑ _y ∈ W, θ^q := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ W, (phi A a x y)^q :=
          sum_le_sum fun y hy => pow_le_pow_left₀ hθ (mem_filter.mp hy).2 _
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hW fun y _ _ =>
          pow_nonneg (phi_nonneg A ha x y) q

end Erdos160.Sifting

#print axioms Erdos160.Sifting.phi_eq_autocorrelation
#print axioms Erdos160.Sifting.sift_bad
#print axioms Erdos160.Sifting.sift_mean
#print axioms Erdos160.Sifting.moment_of_mean
#print axioms Erdos160.Sifting.sift_level

