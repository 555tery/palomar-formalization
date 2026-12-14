module

public import Erdos160.DoubledBohr
/-!
# Nested Bohr sets for the multilevel step

Starting from a regular neighborhood E with radius r, we choose regular
D and D₀ with radii u,z. The inner family H ranges from a set of size
at least .99 |D| to D itself. Each advance of one layer admits ten
differences of elements of D₀, including every initial segment. The
small expansion E₊ at radius r+2u also has size at most 2 |E|.
-/

@[expose] public section

noncomputable section

open Finset

namespace Erdos160

variable {N : ℕ} [NeZero N]
variable {Λ : Finset (Multiplicative (ZMod N) →* ℂ)} {r u z : ℝ} {m : ℕ}

theorem cyclicBohr_path {path : ℕ → ZMod N} (hzero : path 0 = 0)
    (hstep : ∀ i < 10, ∃ t ∈ cyclicBohr Λ z, ∃ t' ∈ cyclicBohr Λ z,
      path (i+1) = path i + (t-t')) (j : ℕ) (hj : j ≤ 10) :
    path j ∈ cyclicBohr Λ (2 * j * z) := by
  induction j with
  | zero =>
    rw [hzero, Nat.cast_zero, mul_zero, zero_mul]
    exact mem_cyclicBohr.mpr (bohr_one le_rfl)
  | succ i ih =>
    obtain ⟨t,ht,t',ht',he⟩ := hstep i hj
    rw [he,Nat.cast_succ, show 2*((i:ℝ)+1)*z = 2*i*z+(z+z) by ring]
    exact cyclicBohr_add (ih (Nat.le_of_succ_le hj)) (cyclicBohr_sub ht ht')

structure NestedBohr (Λ : Finset (Multiplicative (ZMod N) →* ℂ)) (r : ℝ) (m : ℕ)
    (u z : ℝ) (H : ℕ → Finset (ZMod N)) : Prop where
  regular : BohrRegular Λ u
  regular₀ : BohrRegular Λ z
  small : u ≤ 1/10^12/bohrRank Λ * r
  sub : u ≤ r
  sub₀ : z ≤ u
  loss : r ≤ z * (10^27 * bohrRank Λ ^ 2 * m)
  hzero : (H 0).Nonempty
  large : (99/100:ℝ) * (cyclicBohr Λ u).card ≤ (H 0).card
  expand : ((cyclicBohr Λ (r+2*u)).card : ℝ) ≤ 2 * (cyclicBohr Λ r).card
  mono : Monotone H
  inside : ∀ i ≤ m, H i ⊆ cyclicBohr Λ u
  last : H m = cyclicBohr Λ u
  grow : ∀ i, ∀ x ∈ H i, ∀ t ∈ cyclicBohr Λ (20*z), x+t ∈ H (i+1)

namespace NestedBohr

variable {H : ℕ → Finset (ZMod N)}

theorem subScale (h : NestedBohr Λ r m u z H) : u ≤ 1/(10^12 * bohrRank Λ) * r := by
  exact h.small.trans_eq (by ring)

/-- Compose two initial shrinks with the two regular inner scales.
The layer budget m can in particular be L². -/
theorem radius_cost (h : NestedBohr Λ r m u z H) {L d R R₁ : ℝ}
    (hd : bohrRank Λ = d) (hm : (m:ℝ) ≤ L^2)
    (h₁ : 1/10^12/d/2 * R ≤ R₁) (h₂ : 1/10^12/d/2 * R₁ ≤ r) :
    R ≤ z * (10^54 * d^4 * L^2) ∧ R ≤ u * (10^54 * d^4 * L^2) := by
  have hd1 := one_le_bohrRank Λ
  rw [hd] at hd1
  have hd0 : 0 < d := by linarith
  have hz0 := h.regular₀.1
  have hc := h.loss
  rw [hd] at hc
  have h₁' : R ≤ R₁*(2*10^12*d) := by field_simp at h₁; linarith
  have h₂' : R₁ ≤ r*(2*10^12*d) := by field_simp at h₂; linarith
  have hfinal : R ≤ z * (10^54 * d^4 * L^2) := by
    calc
      R ≤ R₁*(2*10^12*d) := h₁'
      _ ≤ r*(2*10^12*d)*(2*10^12*d) := mul_le_mul_of_nonneg_right h₂' (by positivity)
      _ ≤ z*(10^27*d^2*m)*(2*10^12*d)*(2*10^12*d) := by gcongr
      _ = z * (4*10^51 * d^4 * m) := by ring
      _ ≤ z * (10^54 * d^4 * L^2) := by gcongr; norm_num
  exact ⟨hfinal,hfinal.trans (mul_le_mul_of_nonneg_right h.sub₀ (by positivity))⟩

theorem hbuf (h : NestedBohr Λ r m u z H) :
    ∀ i < m, H i ⊆ H (i+1) ∧ H (i+1) ⊆ cyclicBohr Λ u :=
  fun i hi => ⟨h.mono (Nat.le_succ i), h.inside _ hi⟩

theorem hH₀ (h : NestedBohr Λ r m u z H) : H 0 ⊆ cyclicBohr Λ u :=
  h.inside 0 (Nat.zero_le _)

theorem stay (h : NestedBohr Λ r m u z H) {i : ℕ} (hi : i < m) :
    ∀ x ∈ H i, ∀ y ∈ cyclicBohr Λ z, x+y ∈ cyclicBohr Λ u := by
  intro x hx y hy
  have hz := h.regular₀.1
  exact h.inside _ hi (h.grow i x hx y (cyclicBohr_mono Λ (by linarith : z ≤ 20*z) hy))

theorem buffer (h : NestedBohr Λ r m u z H) (i : ℕ) (path : ℕ → ZMod N)
    (hzero : path 0 = 0)
    (hstep : ∀ j < 10, ∃ t ∈ cyclicBohr Λ z, ∃ t' ∈ cyclicBohr Λ z,
      path (j+1) = path j + (t-t')) :
    ∀ j ≤ 10, ∀ x ∈ H i, x + path j ∈ H (i+1) := by
  intro j hj x hx
  have hj' : (j:ℝ) ≤ 10 := by exact_mod_cast hj
  exact h.grow i x hx _ (cyclicBohr_mono Λ
    (mul_le_mul_of_nonneg_right (by linarith : 2*(j:ℝ) ≤ 20) h.regular₀.1.le)
    (cyclicBohr_path hzero hstep j hj))

theorem tuple_buffer (h : NestedBohr Λ r m u z H) {i : ℕ} (_hi : i < m)
    (j : ℕ) (hj : j ≤ 10) (a b : Fin j → ZMod N)
    (ha : ∀ k, a k ∈ cyclicBohr Λ z) (hb : ∀ k, b k ∈ cyclicBohr Λ z) :
    ∀ x ∈ H i, x + ∑ k, (a k - b k) ∈ H (i+1) := by
  intro x hx
  have hj' : (j:ℝ) ≤ 10 := by exact_mod_cast hj
  apply h.grow i x hx
  apply cyclicBohr_mono Λ (mul_le_mul_of_nonneg_right (by linarith : 2*(j:ℝ) ≤ 20)
    h.regular₀.1.le)
  rw [mem_cyclicBohr, ofAdd_sum]
  simp only [sub_eq_add_neg]
  have hs := bohr_translate_pairs (Λ := Λ) (r := 0) (t := z)
    (a := fun k => Multiplicative.ofAdd (a k)) (b := fun k => Multiplicative.ofAdd (b k))
    (bohr_one le_rfl) (fun k => mem_cyclicBohr.mp (ha k)) (fun k => mem_cyclicBohr.mp (hb k))
    (fun γ _ => cyclic_char_norm γ)
  rw [zero_add, one_mul] at hs
  exact hs

end NestedBohr

private theorem nested_shrink {δ : ℝ} (h : BohrRegular Λ r)
    (hp : 0 < δ) (hp' : 2048 * bohrRank Λ * δ ≤ 1/100) :
    (99/100:ℝ) * (cyclicBohr Λ r).card ≤ (cyclicBohr Λ ((1-δ)*r)).card := by
  have he : |-δ| = δ := by rw [abs_neg,abs_of_pos hp]
  have hsize := (abs_le.mp (h.2 (-δ) (by rw [he]; linarith))).1
  rw [he, ← sub_eq_add_neg] at hsize
  rw [cyclicBohr_card,cyclicBohr_card]
  linarith [mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg (α := ℝ) (bohr Λ r).ncard)]

private theorem nested_expand {δ : ℝ} (h : BohrRegular Λ r)
    (hp : 0 < δ) (hp' : 2048 * bohrRank Λ * δ ≤ 1/100) (hu : u ≤ δ*r) :
    ((cyclicBohr Λ (r+2*u)).card : ℝ) ≤ 2 * (cyclicBohr Λ r).card := by
  have hev : |2*δ| = 2*δ := abs_of_pos (by positivity)
  have he : 2048 * bohrRank Λ * |2*δ| ≤ 1 := by rw [hev]; linarith
  have hsize := (abs_le.mp (h.2 (2*δ) he)).2
  have hcard := card_le_card (cyclicBohr_mono Λ (by linarith : r+2*u ≤ (1+2*δ)*r))
  apply (show ((cyclicBohr Λ (r+2*u)).card : ℝ) ≤ (cyclicBohr Λ ((1+2*δ)*r)).card
    by exact_mod_cast hcard).trans
  rw [cyclicBohr_card,cyclicBohr_card]
  linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) (bohr Λ r).ncard)]

private theorem nested_cost {d a b : ℝ}
    (hd : 1 ≤ d) (hr : 0 < r) (hm : 1 ≤ m) (ha : 5/8 ≤ a) (hb : 5/8 ≤ b)
    (hu : u = a * (1/(10^12*d)*r))
    (hz : z = b * (1/(10^12*d)*u/(40*m))) :
    r ≤ z*(10^27 * d^2 * m) := by
  have hd' : 0 < d := by linarith
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hab := mul_le_mul ha hb (by norm_num) (by linarith)
  rw [hz,hu]
  field_simp
  nlinarith

theorem nested_bohr (h : BohrRegular Λ r) (hm : 1 ≤ m) :
    ∃ (u z : ℝ) (H : ℕ → Finset (ZMod N)), NestedBohr Λ r m u z H := by
  have hd := one_le_bohrRank Λ
  have hd' : 0 < bohrRank Λ := by linarith
  have hr := h.1
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  let δ : ℝ := 1/(10^12 * bohrRank Λ)
  have hp : 0 < δ := by unfold δ; positivity
  have hp' : δ ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hsmall : 2048 * bohrRank Λ * δ ≤ 1/100 := by unfold δ; field_simp; norm_num
  obtain ⟨a,⟨ha,ha'⟩,hu⟩ := bohr_regularize Λ (by positivity : 0 < δ*r)
  let u := a*(δ*r)
  have hu0 : 0 < u := hu.1
  have hu1 : u ≤ δ*r := mul_le_of_le_one_left (by positivity) (by linarith)
  obtain ⟨b,⟨hb,hb'⟩,hz⟩ := bohr_regularize Λ (by positivity : 0 < δ*u/(40*m))
  let z := b*(δ*u/(40*m))
  have hz0 : 0 < z := hz.1
  have hz1 : z ≤ δ*u/(40*m) := mul_le_of_le_one_left (by positivity) (by linarith)
  have hz2 : z ≤ u := hz1.trans
    ((div_le_self (by positivity) (by linarith)).trans (mul_le_of_le_one_left hu0.le hp'))
  have hgap : 20*z ≤ δ*u/m := by
    calc
      _ ≤ 20*(δ*u/(40*m)) := mul_le_mul_of_nonneg_left hz1 (by norm_num)
      _ ≤ _ := by field_simp; norm_num
  let R (i : ℕ) := (1-δ)*u+i*(δ*u/m)
  let H (i : ℕ) := cyclicBohr Λ (R i)
  have hR : Monotone R := by
    intro i j hij
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (by positivity))
  have hlast : R m = u := by unfold R; rw [mul_div_cancel₀ _ hm0.ne']; ring
  have hfirst : H 0 = cyclicBohr Λ ((1-δ)*u) := by simp [H,R]
  have hu2 : u ≤ 1/10^12/bohrRank Λ * r := hu1.trans_eq (by unfold δ; ring)
  refine ⟨u,z,H,hu,hz,hu2,hu1.trans (mul_le_of_le_one_left hr.le hp'),hz2,
    nested_cost hd hr hm ha hb rfl rfl, ?_, ?_, nested_expand h hp hsmall hu1,
    (fun _ _ hij => cyclicBohr_mono Λ (hR hij)), ?_, ?_, ?_⟩
  · rw [hfirst]
    exact cyclicBohr_nonempty Λ (mul_nonneg (sub_nonneg.mpr hp') hu0.le)
  · rw [hfirst]
    exact nested_shrink hu hp hsmall
  · intro i hi
    exact cyclicBohr_mono Λ ((hR hi).trans hlast.le)
  · exact congrArg (cyclicBohr Λ) hlast
  · intro i x hx t ht
    have hg : R i + 20*z ≤ R (i+1) := by unfold R; rw [Nat.cast_add,Nat.cast_one]; linarith
    exact cyclicBohr_mono Λ hg (cyclicBohr_add hx ht)

end Erdos160

#print axioms Erdos160.nested_bohr
#print axioms Erdos160.NestedBohr.stay
#print axioms Erdos160.NestedBohr.buffer

#print axioms Erdos160.NestedBohr.radius_cost
#print axioms Erdos160.NestedBohr.tuple_buffer
