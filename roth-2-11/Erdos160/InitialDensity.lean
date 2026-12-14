module

public import Erdos160.CyclicFourier
public import Erdos160.Sifting
public import Erdos160.BohrGeometry
public import Mathlib.Combinatorics.Additive.AP.Three.Defs

@[expose] public section

noncomputable section

open scoped BigOperators ZMod
open Finset
namespace Erdos160
variable {N : ℕ} [NeZero N]

/-!
# Density and the first convolution obstruction

The cardinalities are ordinary, the convolutions normalized by 1/N.
Positive lower bounds for the sizes of the small Bohr sets, and the
upper bound on the size of the enlarged one, are separate hypotheses.
-/

/-- Normalized set density (the ambient space is Z/NZ). -/
def cyclicBeta (A : Finset (ZMod N)) : ℝ := (A.card : ℝ) / N

/-- Indicator normalized to have average one, if A is nonempty. -/
def cyclicMu (A : Finset (ZMod N)) (x : ZMod N) : ℂ := ↑(Sifting.mu A x)

theorem cyclicMu_apply (A : Finset (ZMod N)) (x : ZMod N) :
    cyclicMu A x = if x ∈ A then (N : ℂ) / A.card else 0 := by
  simp only [cyclicMu, Sifting.mu, ZMod.card]
  split <;> simp

theorem cyclicMu_mean {A : Finset (ZMod N)} (hA : A.Nonempty) :
    (N : ℂ)⁻¹ * (∑ x, cyclicMu A x) = 1 := by
  have pA : (A.card : ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr hA).ne'
  have pN : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  simp only [cyclicMu_apply, Fintype.sum_ite_mem, sum_const, nsmul_eq_mul]
  field_simp

theorem cyclicMu_real (A : Finset (ZMod N)) (x : ZMod N) :
    star (cyclicMu A x) = cyclicMu A x := by simp [cyclicMu]

theorem cyclicBeta_pos {A : Finset (ZMod N)} (hA : A.Nonempty) :
    0 < cyclicBeta A :=
  div_pos (by exact_mod_cast card_pos.mpr hA) (by exact_mod_cast NeZero.pos N)

/-- Number of ordered representations x = u+v in U × V. -/
def reprCount (U V : Finset (ZMod N)) (x : ZMod N) : ℕ :=
  (U.filter fun u => x-u ∈ V).card

omit [NeZero N] in
theorem reprCount_comm (U V : Finset (ZMod N)) (x : ZMod N) :
    reprCount U V x = reprCount V U x := by
  refine card_bij (fun u _ => x-u) ?_ ?_ ?_
  · intro u hu
    obtain ⟨hu₁, hu₂⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hu₂, by simpa using hu₁⟩
  · intro _ _ _ _ e
    exact sub_right_inj.mp e
  · intro v hv
    obtain ⟨hv₁, hv₂⟩ := mem_filter.mp hv
    exact ⟨x-v, mem_filter.mpr ⟨hv₂, by simpa using hv₁⟩, sub_sub_cancel x v⟩

omit [NeZero N] in
theorem reprCount_le (U V : Finset (ZMod N)) (x : ZMod N) :
    reprCount U V x ≤ U.card := card_filter_le ..

omit [NeZero N] in
theorem reprCount_full {U V : Finset (ZMod N)} {x : ZMod N}
    (h : ∀ u ∈ U, x-u ∈ V) : reprCount U V x = U.card :=
  congrArg card (filter_true_of_mem h)

omit [NeZero N] in
theorem reprCount_threeAPFree {A : Finset (ZMod N)}
    (hf : ThreeAPFree (↑A : Set (ZMod N))) {y : ZMod N} (hy : y ∈ A) :
    reprCount A A (y+y) = 1 := by
  have he : (A.filter fun u => y+y-u ∈ A) = {y} := by
    ext u
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hu, hv⟩
      exact hf hu hy hv (add_sub_cancel u (y+y))
    · rintro rfl
      exact ⟨hy, by simpa using hy⟩
  rw [reprCount, he, card_singleton]

/-- The β-normalized representation count on the real side. -/
def pairMass (B U V : Finset (ZMod N)) (x : ZMod N) : ℝ :=
  (B.card : ℝ) * reprCount U V x / ((U.card : ℝ) * V.card)

omit [NeZero N] in
theorem pairMass_comm (B U V : Finset (ZMod N)) (x : ZMod N) :
    pairMass B U V x = pairMass B V U x := by
  rw [pairMass, pairMass, reprCount_comm, mul_comm (U.card : ℝ)]

omit [NeZero N] in
theorem pairMass_eq {U V : Finset (ZMod N)} {x : ZMod N} (B : Finset (ZMod N))
    (hU : U.Nonempty) (hx : ∀ u ∈ U, x-u ∈ V) :
    pairMass B U V x = (B.card : ℝ) / V.card := by
  have pU : (U.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hU).ne'
  rw [pairMass, reprCount_full hx, mul_comm (U.card : ℝ), mul_div_mul_right _ _ pU]

omit [NeZero N] in
theorem pairMass_le {U V : Finset (ZMod N)} (B : Finset (ZMod N)) (x : ZMod N)
    (hU : U.Nonempty) : pairMass B U V x ≤ (B.card : ℝ) / V.card := by
  have pU : (U.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hU).ne'
  have hr : (reprCount U V x : ℝ) ≤ U.card := by exact_mod_cast reprCount_le U V x
  rw [pairMass]
  calc
    _ ≤ (B.card : ℝ) * U.card / ((U.card : ℝ) * V.card) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity)) (by positivity)
    _ = _ := by rw [mul_comm (U.card : ℝ), mul_div_mul_right _ _ pU]

/-- Exact normalization, including the empty-set cases. -/
theorem cyclicBeta_conv (B U V : Finset (ZMod N)) (x : ZMod N) :
    (cyclicBeta B : ℂ) * cyclicConv (cyclicMu U) (cyclicMu V) x =
      (pairMass B U V x : ℂ) := by
  have pN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hc : countingConv (cyclicMu U) (cyclicMu V) x =
      (reprCount U V x : ℂ) * ((N : ℂ) / U.card * (N / V.card)) := by
    rw [countingConv, reprCount, ← nsmul_eq_mul, ← sum_const, sum_filter]
    conv_rhs => rw [← Fintype.sum_ite_mem]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : y ∈ U <;> by_cases k : x-y ∈ V <;> simp [h, k, cyclicMu_apply]
  rw [cyclicConv, hc, cyclicBeta, pairMass]
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  calc
    _ = ((N : ℂ)⁻¹ * N) * ((N : ℂ)⁻¹ * N) *
        (B.card * (reprCount U V x : ℂ) * ((U.card : ℂ)⁻¹ * (V.card : ℂ)⁻¹)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ pN, one_mul, one_mul]


theorem cyclicConv_sub_self (f g : ZMod N → ℂ) (x : ZMod N) :
    cyclicConv (f-g) (f-g) x =
      cyclicConv f f x - cyclicConv f g x - cyclicConv g f x + cyclicConv g g x := by
  simp only [cyclicConv, countingConv, Pi.sub_apply, sub_mul, mul_sub, sum_sub_distrib]
  ring

theorem balanced_conv_identity (B A P : Finset (ZMod N)) (x : ZMod N) :
    (cyclicBeta B : ℂ) * cyclicConv (cyclicMu A - cyclicMu P) (cyclicMu A - cyclicMu P) x =
      ((pairMass B A A x - 2 * pairMass B A P x + pairMass B P P x : ℝ) : ℂ) := by
  rw [cyclicConv_sub_self, mul_add, mul_sub, mul_sub, cyclicBeta_conv, cyclicBeta_conv,
    cyclicBeta_conv, cyclicBeta_conv, pairMass_comm B P A]
  push_cast
  ring

omit [NeZero N] in
/-- Conversion of the stopping condition: α²|B| > 4 iff |A|² > 4|B|. -/
theorem density_stop_iff {A B : Finset (ZMod N)} (hB : B.Nonempty) :
    4 < ((A.card : ℝ) / B.card)^2 * B.card ↔ 4 * (B.card : ℝ) < (A.card : ℝ)^2 := by
  have pB : (0 : ℝ) < B.card := by exact_mod_cast card_pos.mpr hB
  rw [show ((A.card : ℝ) / B.card)^2 * B.card = (A.card : ℝ)^2 / B.card by field_simp,
    lt_div_iff₀ pB]

omit [NeZero N] in
theorem pairMass_threeAPFree {A B : Finset (ZMod N)}
    (hf : ThreeAPFree (↑A : Set (ZMod N))) {y : ZMod N} (hy : y ∈ A)
    (hsize : 4 * (B.card : ℝ) < (A.card : ℝ)^2) :
    pairMass B A A (y+y) < 1 / 4 := by
  have pA : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr (show A.Nonempty from ⟨y,hy⟩)
  rw [pairMass, reprCount_threeAPFree hf hy, div_lt_div_iff₀ (by positivity) (by norm_num)]
  push_cast
  linarith only [hsize]

/-- The nontrivial initial obstruction at each doubled point. P is the enlarged
set, B the inner set. Only the displayed inclusion and size ratio are needed. -/
theorem initial_balanced_re {A B P : Finset (ZMod N)}
    (hf : ThreeAPFree (↑A : Set (ZMod N))) {y : ZMod N} (hy : y ∈ A)
    (hsize : 4 * (B.card : ℝ) < (A.card : ℝ)^2)
    (hregular : 3 * (P.card : ℝ) ≤ 4 * B.card)
    (hinc : ∀ z ∈ A, y+y-z ∈ P) :
    ((cyclicBeta B : ℂ) * cyclicConv
      (cyclicMu A - cyclicMu P) (cyclicMu A - cyclicMu P) (y+y)).re ≤ -(1 / 2) := by
  have hP : P.Nonempty := ⟨_, hinc y hy⟩
  have pP : (0 : ℝ) < P.card := by exact_mod_cast card_pos.mpr hP
  have hr : (3 : ℝ) / 4 ≤ (B.card : ℝ) / P.card := by
    rw [le_div_iff₀ pP]
    linarith only [hregular]
  rw [balanced_conv_identity, Complex.ofReal_re, pairMass_eq B ⟨y,hy⟩ hinc]
  linarith only [pairMass_threeAPFree hf hy hsize, pairMass_le (V:=P) B (y+y) hP, hr]

theorem initial_balanced_norm {A B P : Finset (ZMod N)}
    (hf : ThreeAPFree (↑A : Set (ZMod N))) {y : ZMod N} (hy : y ∈ A)
    (hsize : 4 * (B.card : ℝ) < (A.card : ℝ)^2)
    (hregular : 3 * (P.card : ℝ) ≤ 4 * B.card)
    (hinc : ∀ z ∈ A, y+y-z ∈ P) :
    1 / 2 ≤ ‖(cyclicBeta B : ℂ) * cyclicConv
      (cyclicMu A - cyclicMu P) (cyclicMu A - cyclicMu P) (y+y)‖ := by
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  exact le_trans (by linarith only [initial_balanced_re hf hy hsize hregular hinc]) (neg_le_abs _)


/-- Image under the group automorphism y ↦ y + y when N is odd. -/
def doubled (A : Finset (ZMod N)) : Finset (ZMod N) := A.image (fun y => y+y)

omit [NeZero N] in
theorem doubled_card (hodd : Odd N) (A : Finset (ZMod N)) :
    (doubled A).card = A.card := by
  have hunit : IsUnit (2 : ZMod N) := by
    simpa using (ZMod.isUnit_iff_coprime 2 N).mpr (Nat.coprime_two_left.mpr hodd)
  refine card_image_of_injective A fun x y e => hunit.mul_right_inj.mp ?_
  simpa only [two_mul] using e

omit [NeZero N] in
theorem doubled_mono {A B : Finset (ZMod N)} (h : A ⊆ B) :
    doubled A ⊆ doubled B := image_mono _ h

omit [NeZero N] in
theorem doubled_relative_density (hodd : Odd N) (A B : Finset (ZMod N)) :
    ((doubled (A ∩ B)).card : ℝ) / (doubled B).card =
      ((A ∩ B).card : ℝ) / B.card := by
  rw [doubled_card hodd, doubled_card hodd]

/-- Finite presentation of the same Bohr neighborhoods as in BohrGeometry. -/
noncomputable def cyclicBohr
    (Λ : Finset (Multiplicative (ZMod N) →* ℂ)) (r : ℝ) : Finset (ZMod N) := by
  classical
  exact (bohr Λ r).toFinset.map Multiplicative.toAdd.toEmbedding

variable {Λ : Finset (Multiplicative (ZMod N) →* ℂ)} {r s t : ℝ}

@[simp] theorem mem_cyclicBohr {x : ZMod N} :
    x ∈ cyclicBohr Λ r ↔ Multiplicative.ofAdd x ∈ bohr Λ r := by
  classical
  rw [cyclicBohr, mem_map_equiv, Set.mem_toFinset]
  rfl

theorem cyclicBohr_card (Λ : Finset (Multiplicative (ZMod N) →* ℂ)) (r : ℝ) :
    (cyclicBohr Λ r).card = (bohr Λ r).ncard := by
  classical
  rw [cyclicBohr, card_map, Set.ncard_eq_toFinset_card']

theorem cyclicBohr_nonempty (Λ : Finset (Multiplicative (ZMod N) →* ℂ)) (hr : 0 ≤ r) :
    (cyclicBohr Λ r).Nonempty :=
  ⟨0, mem_cyclicBohr.mpr (bohr_one hr)⟩

theorem cyclicBohr_mono (Λ : Finset (Multiplicative (ZMod N) →* ℂ)) (hrs : r ≤ s) :
    cyclicBohr Λ r ⊆ cyclicBohr Λ s :=
  fun _ hx => mem_cyclicBohr.mpr (bohr_mono_radius hrs (mem_cyclicBohr.mp hx))

theorem cyclic_char_norm (γ : Multiplicative (ZMod N) →* ℂ) (z : Multiplicative (ZMod N)) :
    ‖γ z‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (orderOf_pos z).ne').mp
  rw [← norm_pow, ← map_pow, pow_orderOf_eq_one, map_one, norm_one, one_pow]

theorem cyclicBohr_add {x y : ZMod N} (hx : x ∈ cyclicBohr Λ r) (hy : y ∈ cyclicBohr Λ s) :
    x+y ∈ cyclicBohr Λ (r+s) :=
  mem_cyclicBohr.mpr (bohr_mul (mem_cyclicBohr.mp hx) (mem_cyclicBohr.mp hy)
    (fun γ _ => cyclic_char_norm γ))

theorem cyclicBohr_neg {x : ZMod N} (hx : x ∈ cyclicBohr Λ r) : -x ∈ cyclicBohr Λ r :=
  mem_cyclicBohr.mpr (bohr_inv (mem_cyclicBohr.mp hx) (fun γ _ => cyclic_char_norm γ))

theorem cyclicBohr_sub {x y : ZMod N} (hx : x ∈ cyclicBohr Λ r) (hy : y ∈ cyclicBohr Λ s) :
    x-y ∈ cyclicBohr Λ (r+s) := by
  rw [sub_eq_add_neg]
  exact cyclicBohr_add hx (cyclicBohr_neg hy)

theorem doubled_cyclicBohr_sub {x z : ZMod N} (hx : x ∈ doubled (cyclicBohr Λ s))
    (hz : z ∈ cyclicBohr Λ r) (hrs : r+2*s ≤ t) : x-z ∈ cyclicBohr Λ t := by
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  exact cyclicBohr_mono Λ (by linarith : s+s+r ≤ t)
    (cyclicBohr_sub (cyclicBohr_add hy hy) hz)

/-- §1, pointwise lower bound on 2·(A∩B₂) with no assumed mixed-convolution
estimate. Parameters are B₁ = B(r), B₂ = B(s), B₊ = B(t). -/
theorem initial_bohr_obstruction {A : Finset (ZMod N)}
    (hf : ThreeAPFree (↑A : Set (ZMod N))) (hsr : s ≤ r) (hrt : r + 2*s ≤ t)
    (hsize : 4 * ((cyclicBohr Λ r).card : ℝ) < ((A ∩ cyclicBohr Λ r).card : ℝ)^2)
    (hregular : 3 * ((cyclicBohr Λ t).card : ℝ) ≤ 4 * (cyclicBohr Λ r).card)
    {x : ZMod N} (hx : x ∈ doubled (A ∩ cyclicBohr Λ s)) :
    let f := cyclicMu (A ∩ cyclicBohr Λ r) - cyclicMu (cyclicBohr Λ t)
    1 / 2 ≤ ‖(cyclicBeta (cyclicBohr Λ r) : ℂ) * cyclicConv f f x‖ := by
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  obtain ⟨hyA, hyB⟩ := mem_inter.mp hy
  have hy' : y ∈ A ∩ cyclicBohr Λ r := mem_inter.mpr ⟨hyA,cyclicBohr_mono Λ hsr hyB⟩
  apply initial_balanced_norm (hf.mono (coe_subset.mpr inter_subset_left)) hy' hsize hregular
  intro z hz
  exact doubled_cyclicBohr_sub (mem_image.mpr ⟨y, hyB, rfl⟩) (mem_inter.mp hz).2 hrt


/-- Coordinates relative to the translate x+U. -/
def translatedPart (A U : Finset (ZMod N)) (x : ZMod N) : Finset (ZMod N) :=
  U.filter fun y => x+y ∈ A

omit [NeZero N] in
theorem translatedPart_free {A : Finset (ZMod N)} (hf : ThreeAPFree (↑A : Set (ZMod N)))
    (U : Finset (ZMod N)) (x : ZMod N) :
    ThreeAPFree (↑(translatedPart A U x) : Set (ZMod N)) := by
  intro u hu v hv w hw he
  apply add_left_cancel (a := x)
  exact hf (mem_filter.mp hu).2 (mem_filter.mp hv).2 (mem_filter.mp hw).2
    (by linear_combination he)

omit [NeZero N] in
theorem translatedPart_subset (A U : Finset (ZMod N)) (x : ZMod N) :
    translatedPart A U x ⊆ U := filter_subset .. 

omit [NeZero N] in
theorem translatedPart_inter {U V : Finset (ZMod N)} (A : Finset (ZMod N))
    (h : V ⊆ U) (x : ZMod N) :
    translatedPart A U x ∩ V = translatedPart A V x := by
  ext y
  simp only [translatedPart, mem_inter, mem_filter]
  exact ⟨fun h' => ⟨h'.2,h'.1.2⟩, fun h' => ⟨⟨h h'.1,h'.2⟩,h'.1⟩⟩

omit [NeZero N] in
theorem translatedPart_sum {A U T : Finset (ZMod N)}
    (hT : ∀ a ∈ A, ∀ u ∈ U, a-u ∈ T) :
    (∑ x ∈ T, (translatedPart A U x).card) = U.card * A.card := by
  simp only [translatedPart, card_filter]
  rw [sum_comm]
  refine sum_const_nat ?_
  intro u hu
  rw [← card_filter]
  refine card_bij (fun x _ => x+u) ?_ ?_ ?_
  · intro x hx
    exact (mem_filter.mp hx).2
  · intro _ _ _ _ he
    exact add_right_cancel he
  · intro a ha
    exact ⟨a-u, mem_filter.mpr ⟨hT a ha u hu, by simpa using ha⟩, sub_add_cancel _ _⟩

def translatedDensity (A U : Finset (ZMod N)) (x : ZMod N) : ℝ :=
  ((translatedPart A U x).card : ℝ) / U.card

omit [NeZero N] in
theorem translatedDensity_sum {A U T : Finset (ZMod N)} (hU : U.Nonempty)
    (hT : ∀ a ∈ A, ∀ u ∈ U, a-u ∈ T) :
    (∑ x ∈ T, translatedDensity A U x) = (A.card : ℝ) := by
  have pU : (U.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hU).ne'
  simp only [translatedDensity, div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum,
    translatedPart_sum hT, Nat.cast_mul]
  field_simp

omit [NeZero N] in
/-- Two-scale averaging. The winning alternative can use a single common
translate; it is not sufficient to choose two unrelated shifts. -/
theorem translated_dichotomy {A U V T : Finset (ZMod N)}
    (hU : U.Nonempty) (hV : V.Nonempty)
    (htU : ∀ a ∈ A, ∀ u ∈ U, a-u ∈ T) (htV : ∀ a ∈ A, ∀ v ∈ V, a-v ∈ T)
    {p q : ℝ} (hbudget : (p+q) * T.card < 2 * A.card) :
    ∃ x ∈ T, p ≤ translatedDensity A U x ∨ p ≤ translatedDensity A V x ∨
      (q ≤ translatedDensity A U x ∧ q ≤ translatedDensity A V x) := by
  have havg : (∑ _x ∈ T, (p+q)) <
      ∑ x ∈ T, (translatedDensity A U x + translatedDensity A V x) := by
    rw [sum_const, nsmul_eq_mul, sum_add_distrib, translatedDensity_sum hU htU,
      translatedDensity_sum hV htV]
    linarith only [hbudget]
  obtain ⟨x, hx, hg⟩ := exists_lt_of_sum_lt havg
  refine ⟨x, hx, ?_⟩
  by_cases hu : p ≤ translatedDensity A U x
  · exact Or.inl hu
  by_cases hv : p ≤ translatedDensity A V x
  · exact Or.inr (Or.inl hv)
  exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bohr_density_dichotomy {A : Finset (ZMod N)} {R : ℝ}
    (hA : A.Nonempty) (hAB : A ⊆ cyclicBohr Λ R) (hs : 0 ≤ s)
    (hsr : s ≤ r) (ht : R+r ≤ t)
    (hreg : ((cyclicBohr Λ t).card : ℝ) ≤
      (1+1/10000000) * (cyclicBohr Λ R).card) :
    let α := (A.card : ℝ) / (cyclicBohr Λ R).card
    ∃ x ∈ cyclicBohr Λ t, (1+1/1000000) * α ≤ translatedDensity A (cyclicBohr Λ r) x ∨
      (1+1/1000000) * α ≤ translatedDensity A (cyclicBohr Λ s) x ∨
      ((1-1/10000) * α ≤ translatedDensity A (cyclicBohr Λ r) x ∧
        (1-1/10000) * α ≤ translatedDensity A (cyclicBohr Λ s) x) := by
  let B := cyclicBohr Λ R
  let T := cyclicBohr Λ t
  let α := (A.card : ℝ) / B.card
  have pA : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
  have pB : (0 : ℝ) < B.card := by exact_mod_cast card_pos.mpr (hA.mono hAB)
  have pα : 0 < α := div_pos pA pB
  have htU : ∀ a ∈ A, ∀ u ∈ cyclicBohr Λ r, a-u ∈ T :=
    fun _ ha _ hu => cyclicBohr_mono Λ ht (cyclicBohr_sub (hAB ha) hu)
  have htV : ∀ a ∈ A, ∀ v ∈ cyclicBohr Λ s, a-v ∈ T :=
    fun a ha v hv => htU a ha v (cyclicBohr_mono Λ hsr hv)
  apply translated_dichotomy (cyclicBohr_nonempty Λ (hs.trans hsr))
    (cyclicBohr_nonempty Λ hs) htU htV
  have e : α * B.card = A.card := div_mul_cancel₀ _ pB.ne'
  have p : α * T.card ≤ α * ((1+1/10000000) * B.card) :=
    mul_le_mul_of_nonneg_left hreg pα.le
  change ((1+1/1000000) * α + (1-1/10000) * α) * T.card < 2 * A.card
  linarith only [p, e, pA]


/-- The reflected set. This is a finite-set operation, not a conjugation
on coefficients. -/
def reflected (A : Finset (ZMod N)) : Finset (ZMod N) := A.image (fun x => -x)

omit [NeZero N] in
theorem mem_reflected {x : ZMod N} {A : Finset (ZMod N)} :
    x ∈ reflected A ↔ -x ∈ A := by
  simp only [reflected, mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa using hy
  · exact fun h => ⟨-x,h,neg_neg _⟩

omit [NeZero N] in
@[simp] theorem reflected_card (A : Finset (ZMod N)) :
    (reflected A).card = A.card := card_image_of_injective A neg_injective

theorem reflected_cyclicBohr (Λ : Finset (Multiplicative (ZMod N) →* ℂ)) (r : ℝ) :
    reflected (cyclicBohr Λ r) = cyclicBohr Λ r := by
  ext x
  rw [mem_reflected]
  exact ⟨fun h => by simpa only [neg_neg] using cyclicBohr_neg h, cyclicBohr_neg⟩

theorem cyclicMu_reflected (A : Finset (ZMod N)) (x : ZMod N) :
    cyclicMu (reflected A) x = cyclicMu A (-x) := by
  simp only [cyclicMu_apply, mem_reflected, reflected_card]

theorem cyclicCorr_mu (U V : Finset (ZMod N)) :
    cyclicCorr (cyclicMu U) (cyclicMu V) = cyclicConv (cyclicMu U) (cyclicMu (reflected V)) := by
  rw [cyclicCorr]
  exact congrArg (cyclicConv (cyclicMu U)) (funext fun x => by
    rw [cyclicMu_real, cyclicMu_reflected])

/-- The same φ(x-y) as in the two finite sifting lemmas. -/
theorem cyclicBeta_corr_phi {B A : Finset (ZMod N)} (hA : A.Nonempty)
    (hB : B.Nonempty) (x y : ZMod N) :
    (cyclicBeta B : ℂ) * cyclicCorr (cyclicMu A) (cyclicMu A) (x-y) =
      (Sifting.phi A ((A.card : ℝ) / B.card) x y : ℂ) := by
  rw [Sifting.phi_eq_autocorrelation hA hB, ZMod.card]
  have hs : countingConv (cyclicMu A) (fun z => star (cyclicMu A (-z))) (x-y) =
      (↑(∑ u : ZMod N, Sifting.mu A (x-y+u) * Sifting.mu A u) : ℂ) := by
    rw [countingConv, Complex.ofReal_sum]
    refine Fintype.sum_equiv (Equiv.subRight (x-y)) _ _ ?_
    intro z
    change cyclicMu A z * star (cyclicMu A (-(x-y-z))) =
      (↑(Sifting.mu A (x-y+(z-(x-y))) * Sifting.mu A (z-(x-y))) : ℂ)
    rw [cyclicMu_real, neg_sub, add_sub_cancel, Complex.ofReal_mul]
    rfl
  rw [cyclicCorr, cyclicConv, hs, cyclicBeta, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast,
    div_eq_mul_inv _ (N : ℂ), div_eq_mul_inv _ (N : ℂ)]
  ring

theorem balanced_corr_identity (B A P : Finset (ZMod N)) (x : ZMod N) :
    (cyclicBeta B : ℂ) * cyclicCorr (cyclicMu A - cyclicMu P) (cyclicMu A - cyclicMu P) x =
      ((pairMass B A (reflected A) x - pairMass B A (reflected P) x -
        pairMass B P (reflected A) x + pairMass B P (reflected P) x : ℝ) : ℂ) := by
  have he : (fun z => star ((cyclicMu A - cyclicMu P) (-z))) =
      cyclicMu (reflected A) - cyclicMu (reflected P) := by
    funext z
    rw [Pi.sub_apply, Pi.sub_apply, star_sub, cyclicMu_real, cyclicMu_real,
      cyclicMu_reflected, cyclicMu_reflected]
  have hc : cyclicConv (cyclicMu A - cyclicMu P) (cyclicMu (reflected A) - cyclicMu (reflected P)) x =
      cyclicConv (cyclicMu A) (cyclicMu (reflected A)) x -
      cyclicConv (cyclicMu A) (cyclicMu (reflected P)) x -
      cyclicConv (cyclicMu P) (cyclicMu (reflected A)) x +
      cyclicConv (cyclicMu P) (cyclicMu (reflected P)) x := by
    simp only [cyclicConv, countingConv, Pi.sub_apply, sub_mul, mul_sub, sum_sub_distrib]
    ring
  rw [cyclicCorr, he, hc, mul_add, mul_sub, mul_sub, cyclicBeta_conv, cyclicBeta_conv,
    cyclicBeta_conv, cyclicBeta_conv]
  push_cast
  rfl

omit [NeZero N] in
theorem pairMass_lower {B P : Finset (ZMod N)} {x : ZMod N} (hBP : B ⊆ P)
    (hinc : ∀ z ∈ B, x-z ∈ P) :
    ((B.card : ℝ) / P.card)^2 ≤ pairMass B P P x := by
  have hr : (B.card : ℝ) ≤ reprCount P P x := by
    exact_mod_cast card_le_card (show B ⊆ P.filter (fun z => x-z ∈ P) from
      fun z hz => mem_filter.mpr ⟨hBP hz, hinc z hz⟩)
  rw [pairMass, div_pow, sq, sq]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity)) (by positivity)

theorem initial_corr_estimate {A B P : Finset (ZMod N)} (hA : A.Nonempty)
    (hAB : A ⊆ B) (hBP : B ⊆ P) (hsymm : reflected P = P)
    (hreg : 999 * (P.card : ℝ) ≤ 1000 * B.card) {x : ZMod N}
    (hinc : ∀ z ∈ B, x-z ∈ P) (hinc' : ∀ z ∈ A, x+z ∈ P) :
    let f := cyclicMu A - cyclicMu P
    |((cyclicBeta B : ℂ) * cyclicCorr (cyclicMu A) (cyclicMu A) x).re -
      (1 + ((cyclicBeta B : ℂ) * cyclicCorr f f x).re)| ≤ 1 / 1000 := by
  have hP := (hA.mono hAB).mono hBP
  have pP : (0 : ℝ) < P.card := by exact_mod_cast card_pos.mpr hP
  have hr : (999 : ℝ) / 1000 ≤ (B.card : ℝ) / P.card := by
    rw [le_div_iff₀ pP]
    linarith only [hreg]
  have hA' : (reflected A).Nonempty := by
    rw [← card_pos, reflected_card]
    exact card_pos.mpr hA
  have h₁ : ∀ z ∈ A, x-z ∈ P := fun z hz => hinc z (hAB hz)
  have h₂ : ∀ z ∈ reflected A, x-z ∈ P := by
    intro z hz
    simpa only [sub_eq_add_neg] using hinc' (-z) (mem_reflected.mp hz)
  dsimp only
  rw [cyclicCorr_mu, cyclicBeta_conv, balanced_corr_identity, hsymm,
    pairMass_comm B P (reflected A), pairMass_eq B hA h₁, pairMass_eq B hA' h₂,
    Complex.ofReal_re, Complex.ofReal_re]
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [pairMass_le (V:=P) B x hP, hr]
  · nlinarith only [pairMass_lower hBP hinc, sq_nonneg ((B.card : ℝ) / P.card - 1)]


theorem cyclicCorr_mu_nonzero {H : Finset (ZMod N)} {x : ZMod N}
    (h : cyclicCorr (cyclicMu H) (cyclicMu H) x ≠ 0) :
    ∃ u ∈ H, ∃ v ∈ H, u-v = x := by
  by_contra! hbad
  apply h
  rw [cyclicCorr, cyclicConv, countingConv]
  suffices hs : (∑ y, cyclicMu H y * star (cyclicMu H (-(x-y)))) = 0 by rw [hs, mul_zero]
  apply sum_eq_zero
  intro u _
  by_cases hu : u ∈ H
  · have hv : u-x ∉ H := fun hv => hbad u hu (u-x) hv (sub_sub_cancel _ _)
    rw [neg_sub, cyclicMu_real, cyclicMu_apply H (u-x), if_neg hv, mul_zero]
  · rw [cyclicMu_apply H u, if_neg hu, zero_mul]

theorem cyclicCorr_bohr_support {H : Finset (ZMod N)} (hH : H ⊆ cyclicBohr Λ s)
    {x : ZMod N} (h : cyclicCorr (cyclicMu H) (cyclicMu H) x ≠ 0) :
    x ∈ cyclicBohr Λ (s+s) := by
  obtain ⟨u, hu, v, hv, rfl⟩ := cyclicCorr_mu_nonzero h
  exact cyclicBohr_sub (hH hu) (hH hv)

/-- On the complete difference set of H (hence on the support of ν), the
normalized correlation differs from the balanced correlation plus one
by at most 0.001. Here H is contained in the Bohr neighborhood at s. -/
theorem initial_bohr_correlation {A H : Finset (ZMod N)} (hA : A.Nonempty)
    (hAB : A ⊆ cyclicBohr Λ r) (hH : H ⊆ cyclicBohr Λ s)
    (hs : 0 ≤ s) (hrt : r + 2*s ≤ t)
    (hreg : 999 * ((cyclicBohr Λ t).card : ℝ) ≤ 1000 * (cyclicBohr Λ r).card)
    {u v : ZMod N} (hu : u ∈ H) (hv : v ∈ H) :
    let B := cyclicBohr Λ r
    let f := cyclicMu A - cyclicMu (cyclicBohr Λ t)
    |Sifting.phi A ((A.card : ℝ) / B.card) u v -
      (1 + ((cyclicBeta B : ℂ) * cyclicCorr f f (u-v)).re)| ≤ 1 / 1000 := by
  have hd := cyclicBohr_sub (hH hu) (hH hv)
  have he : s+s+r ≤ t := by linarith
  have hb := cyclicBohr_mono Λ (by linarith : r ≤ t)
  have hm := initial_corr_estimate hA hAB hb (reflected_cyclicBohr Λ t) hreg
    (x := u-v) (fun _ hz => cyclicBohr_mono Λ he (cyclicBohr_sub hd hz))
    (fun _ hz => cyclicBohr_mono Λ he (cyclicBohr_add hd (hAB hz)))
  dsimp only at hm ⊢
  rw [cyclicBeta_corr_phi hA (hA.mono hAB), Complex.ofReal_re] at hm
  exact hm

end Erdos160

#print axioms Erdos160.cyclicBeta_conv
#print axioms Erdos160.doubled_relative_density
#print axioms Erdos160.initial_bohr_obstruction
#print axioms Erdos160.bohr_density_dichotomy
#print axioms Erdos160.initial_bohr_correlation
#print axioms Erdos160.cyclicCorr_bohr_support

