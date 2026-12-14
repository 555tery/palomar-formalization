module

public import Erdos160.BohrGeometry
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

/-!
# Bohr volume and regular radius selection

A two-coordinate binning argument costs a harmless factor two in the rank
in the volume estimate. Regularization uses the finite Vitali covering lemma
on level sets of the logarithm of the cardinality.
-/

@[expose] public section

namespace Erdos160

open Set Metric MeasureTheory

variable {G : Type*} [CommGroup G] [Finite G]

theorem finite_char_norm_one (γ : G →* ℂ) (z : G) : ‖γ z‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (orderOf_pos z).ne').mp
  rw [← norm_pow, ← map_pow, pow_orderOf_eq_one, map_one, norm_one, one_pow]

noncomputable def bin (r t x : ℝ) : Fin (⌊4*r/t⌋₊+1) :=
  ⟨min ⌊(x+r)*2/t⌋₊ ⌊4*r/t⌋₊, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem bin_value {r t x : ℝ} (ht : 0 < t) (hx : |x| ≤ r) :
    (bin r t x).val = ⌊(x+r)*2/t⌋₊ := by
  apply min_eq_left
  apply Nat.floor_mono
  apply div_le_div_of_nonneg_right _ ht.le
  linarith [(abs_le.mp hx).2]

theorem same_bin {r t x y : ℝ} (ht : 0 < t) (hx : |x| ≤ r) (hy : |y| ≤ r)
    (h : bin r t x = bin r t y) : |x-y| ≤ t/2 := by
  have he := congrArg Fin.val h
  rw [bin_value ht hx, bin_value ht hy] at he
  have hx' : 0 ≤ (x+r)*2/t :=
    div_nonneg (mul_nonneg (by linarith [(abs_le.mp hx).1]) (by norm_num)) ht.le
  have hy' : 0 ≤ (y+r)*2/t :=
    div_nonneg (mul_nonneg (by linarith [(abs_le.mp hy).1]) (by norm_num)) ht.le
  have hx₀ := Nat.floor_le hx'
  have hy₀ := Nat.floor_le hy'
  have hx₁ := Nat.lt_floor_add_one ((x+r)*2/t)
  have hy₁ := Nat.lt_floor_add_one ((y+r)*2/t)
  rw [he] at hx₀ hx₁
  have hxy : (x+r)*2/t - (y+r)*2/t ≤ 1 := by linarith
  have hyx : (y+r)*2/t - (x+r)*2/t ≤ 1 := by linarith
  rw [← sub_div, div_le_iff₀ ht] at hxy hyx
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem bohr_packing (Λ : Finset (G →* ℂ)) {r t : ℝ} (ht : 0 < t) :
    (bohr Λ r).ncard ≤ (bohr Λ t).ncard * (⌊4*r/t⌋₊ + 1) ^ (2*Λ.card) := by
  classical
  let _ := Fintype.ofFinite G
  let C := (γ : ↥Λ) → Fin (⌊4*r/t⌋₊ + 1) × Fin (⌊4*r/t⌋₊ + 1)
  let c : G → C := fun x γ =>
    (bin r t (1 - γ.val x).re, bin r t (1 - γ.val x).im)
  have label : ∀ x ∈ bohr Λ r, ∀ y ∈ bohr Λ r, c x = c y → x*y⁻¹ ∈ bohr Λ t := by
    intro x hx y hy he γ hγ
    have hh := congrFun he (⟨γ,hγ⟩ : ↥Λ)
    have re := same_bin ht ((Complex.abs_re_le_norm _).trans (hx γ hγ))
        ((Complex.abs_re_le_norm _).trans (hy γ hγ)) (congrArg Prod.fst hh)
    have im := same_bin ht ((Complex.abs_im_le_norm _).trans (hx γ hγ))
        ((Complex.abs_im_le_norm _).trans (hy γ hγ)) (congrArg Prod.snd hh)
    have hd : ‖(1-γ x) - (1-γ y)‖ ≤ t := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.sub_re, Complex.sub_im]
      linarith
    have hz : (1-γ (x*y⁻¹)) * γ y = (1-γ x)-(1-γ y) := by
      rw [sub_mul, one_mul, ← map_mul, inv_mul_cancel_right]
      ring
    rw [← hz, norm_mul, finite_char_norm_one, mul_one] at hd
    exact hd
  have hcard : (Finset.univ : Finset C).card = (⌊4*r/t⌋₊ + 1) ^ (2*Λ.card) := by
    unfold C
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_coe, pow_mul, sq]
  rw [← hcard, ncard_eq_toFinset_card', ncard_eq_toFinset_card']
  apply Finset.card_le_mul_card_image_of_maps_to (f := c) (fun _ _ => Finset.mem_univ _)
  intro w _
  let F := (bohr Λ r).toFinset.filter (fun x => c x = w)
  by_cases hn : F.Nonempty
  · obtain ⟨y,hy⟩ := hn
    obtain ⟨hy₁,hy₂⟩ := Finset.mem_filter.mp hy
    refine Finset.card_le_card_of_injOn (fun x => x*y⁻¹) ?_ ?_
    · intro x hx
      obtain ⟨hx₁,hx₂⟩ := Finset.mem_filter.mp hx
      exact Set.mem_toFinset.mpr (label x (Set.mem_toFinset.mp hx₁)
        y (Set.mem_toFinset.mp hy₁) (hx₂.trans hy₂.symm))
    · intro x _ y' _ he
      exact mul_right_cancel he
  · change F.card ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
    exact Nat.zero_le _

theorem bohr_relative_volume (Λ : Finset (G →* ℂ)) {r t : ℝ} (hr : 0 < r)
    (ht : 0 < t) (ht' : t ≤ 1) :
    (t/5) ^ (2*Λ.card) * ((bohr Λ r).ncard : ℝ) ≤ ((bohr Λ (t*r)).ncard : ℝ) := by
  let m := ⌊4*r/(t*r)⌋₊ + 1
  have hc : ((bohr Λ r).ncard : ℝ) ≤ ((bohr Λ (t*r)).ncard : ℝ) * (m:ℝ)^(2*Λ.card) := by
    exact_mod_cast bohr_packing Λ (r := r) (mul_pos ht hr)
  have hm : t/5*(m:ℝ) ≤ 1 := by
    dsimp [m]
    rw [Nat.cast_add, Nat.cast_one]
    have h := Nat.floor_le (show 0 ≤ 4*r/(t*r) by positivity)
    rw [le_div_iff₀ (mul_pos ht hr)] at h
    have h' : (⌊4*r/(t*r)⌋₊:ℝ) * t ≤ 4 := by
      apply le_of_mul_le_mul_right _ hr
      rw [mul_assoc]
      exact h
    nlinarith
  calc
    _ ≤ (t/5)^(2*Λ.card) * (((bohr Λ (t*r)).ncard : ℝ) * (m:ℝ)^(2*Λ.card)) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = (t/5*(m:ℝ))^(2*Λ.card) * ((bohr Λ (t*r)).ncard : ℝ) := by rw [mul_pow]; ring
    _ ≤ 1 * ((bohr Λ (t*r)).ncard : ℝ) :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) hm) (by positivity)
    _ = _ := one_mul _

/-- For any monotone function with controlled oscillation, find a point
with controlled oscillation on all centered intervals up to radius 1/8.
Only monotonicity on [1/2,1] is used, not continuity. -/
theorem exists_regular_level (f : ℝ → ℝ) (hf : MonotoneOn f (Icc (1/2) 1))
    {d : ℝ} (hd : 0 < d) (hbounded : f 1 - f (1/2) ≤ 16*d) :
    ∃ x ∈ Icc (5/8:ℝ) (7/8), ∀ h : ℝ, 0 < h → h ≤ 1/8 →
      f (x+h) - f (x-h) ≤ 1024*d*h := by
  classical
  by_contra! hbad
  let I := Icc (5/8:ℝ) (7/8)
  have ex : ∀ i : I, ∃ h : ℝ, 0 < h ∧ h ≤ 1/8 ∧
      1024*d*h < f (i.val+h) - f (i.val-h) := fun i => hbad i.val i.property
  choose r hr using ex
  have cov : I ⊆ ⋃ i : I, ball i.val (r i) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, mem_ball_self (hr ⟨x,hx⟩).1⟩
  have hI : IsCompact I := isCompact_Icc
  obtain ⟨t,ht⟩ := hI.elim_finite_subcover (fun i : I => ball i.val (r i))
    (fun _ => isOpen_ball) cov
  obtain ⟨u,hu,udisj,huc⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall (↑t : Set I)
      (fun i => i.val) r (1/8) (fun i _ => (hr i).2.1) 4 (by norm_num)
  let U := (t.finite_toSet.subset hu).toFinset
  have hU : (↑U : Set I) = u := by simp [U]
  have hcov : I ⊆ ⋃ i ∈ U, closedBall i.val (4*r i) := by
    intro x hx
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (ht hx)
    obtain ⟨j,hj,hsub⟩ := huc i hi
    have hj' : j ∈ U := by change j ∈ (↑U : Set I); rwa [hU]
    exact mem_iUnion₂.mpr ⟨j,hj',hsub (ball_subset_closedBall hx')⟩
  have hvol : 1/4 ≤ 8 * ∑ i ∈ U, r i := by
    have hfin : volume (⋃ i ∈ U, closedBall i.val (4*r i)) ≠ ⊤ := by
      exact measure_biUnion_ne_top (μ := volume) (f := fun i : I => closedBall i.val (4*r i))
        U.finite_toSet (fun _ _ => (isCompact_closedBall _ _).measure_ne_top)
    have h := (measureReal_mono (μ := volume) hcov hfin).trans
      (measureReal_biUnion_finset_le U _)
    change volume.real (Icc (5/8 : ℝ) (7/8)) ≤ _ at h
    rw [Real.volume_real_Icc] at h
    norm_num at h
    refine h.trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Real.volume_real_closedBall (by linarith [(hr i).1])]
    exact le_of_eq (by ring)
  have hend (i : I) : i.val-r i ∈ Icc (1/2:ℝ) 1 ∧ i.val+r i ∈ Icc (1/2:ℝ) 1 := by
    have a : (5/8:ℝ) ≤ i.val := i.property.1
    have b : i.val ≤ (7/8:ℝ) := i.property.2
    have c := (hr i).1
    have e := (hr i).2.1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let F : I → Set ℝ := fun i => Ioo (f (i.val-r i)) (f (i.val+r i))
  have hdis : (↑U : Set I).PairwiseDisjoint F := by
    rw [hU]
    intro i hi j hj hne
    have hsep : Disjoint (closedBall i.val (r i)) (closedBall j.val (r j)) :=
      udisj hi hj hne
    rw [Real.closedBall_eq_Icc, Real.closedBall_eq_Icc] at hsep
    have sep : i.val + r i ≤ j.val - r j ∨ j.val + r j ≤ i.val - r i := by
      by_contra! hn
      have hri := (hr i).1
      have hrj := (hr j).1
      apply Set.disjoint_left.mp hsep (show max (i.val-r i) (j.val-r j) ∈
          Icc (i.val-r i) (i.val+r i) from
        ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩)
      exact ⟨le_max_right _ _, max_le (by linarith) (by linarith)⟩
    exact Ioo_disjoint_Ioo.mpr (by
      rcases sep with s | s
      · exact le_trans (min_le_left _ _)
          ((hf (hend i).2 (hend j).1 s).trans (le_max_right _ _))
      · exact le_trans (min_le_right _ _)
          ((hf (hend j).2 (hend i).1 s).trans (le_max_left _ _)))
  have hsub : (⋃ i ∈ U, F i) ⊆ Ioo (f (1/2)) (f 1) := by
    intro y hy
    obtain ⟨i, _, hiy⟩ := mem_iUnion₂.mp hy
    have hl := hf (show (1/2:ℝ) ∈ Icc (1/2:ℝ) 1 by norm_num) (hend i).1 (hend i).1.1
    have hu' := hf (hend i).2 (show (1:ℝ) ∈ Icc (1/2:ℝ) 1 by norm_num) (hend i).2.2
    exact ⟨lt_of_le_of_lt hl hiy.1, lt_of_lt_of_le hiy.2 hu'⟩
  have hsum : 1024*d*(∑ i ∈ U, r i) ≤ 16*d := by
    calc
      _ ≤ ∑ i ∈ U, volume.real (F i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        dsimp [F]
        rw [Real.volume_real_Ioo]
        exact ((hr i).2.2.le).trans (le_max_left _ _)
      _ = volume.real (⋃ i ∈ U, F i) := by
        symm
        exact measureReal_biUnion_finset hdis (fun _ _ => measurableSet_Ioo)
          (fun i _ => measure_Ioo_lt_top.ne)
      _ ≤ volume.real (Ioo (f (1/2)) (f 1)) := measureReal_mono hsub measure_Ioo_lt_top.ne
      _ ≤ 16*d := by
        rw [Real.volume_real_Ioo]
        exact max_le hbounded (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hvol hd.le]

/-- We record the rank at least one, including for the empty family of characters. -/
noncomputable def bohrRank (Λ : Finset (G →* ℂ)) : ℝ := max 1 (Λ.card : ℝ)

omit [Finite G] in
theorem one_le_bohrRank (Λ : Finset (G →* ℂ)) : 1 ≤ bohrRank Λ := le_max_left _ _

theorem bohr_card_pos (Λ : Finset (G →* ℂ)) {r : ℝ} (hr : 0 ≤ r) :
    0 < ((bohr Λ r).ncard : ℝ) := by
  have hc : 0 < (bohr Λ r).ncard := (ncard_pos (Set.toFinite (bohr Λ r))).mpr ⟨1,bohr_one hr⟩
  exact_mod_cast hc

theorem bohr_log_doubling (Λ : Finset (G →* ℂ)) {r : ℝ} (hr : 0 < r) :
    Real.log ((bohr Λ r).ncard : ℝ) - Real.log ((bohr Λ (r/2)).ncard : ℝ) ≤
      16 * bohrRank Λ := by
  have hc := bohr_packing Λ (r := r) (show (0:ℝ) < r/2 by positivity)
  have he : 4*r/(r/2) = 8 := by field_simp; ring
  rw [he] at hc
  norm_num at hc
  have hc' : ((bohr Λ r).ncard : ℝ) ≤ ((bohr Λ (r/2)).ncard : ℝ) * (9:ℝ)^(2*Λ.card) := by
    exact_mod_cast hc
  have hp := bohr_card_pos Λ (show (0:ℝ) ≤ r/2 by positivity)
  have hl := Real.log_le_log (bohr_card_pos Λ hr.le) hc'
  rw [Real.log_mul hp.ne' (by positivity), Real.log_pow] at hl
  push_cast at hl
  have hn : Real.log 9 ≤ 8 := by
    convert Real.log_le_sub_one_of_pos (show (0:ℝ) < 9 by norm_num) using 1
    norm_num
  have hb : (Λ.card:ℝ) ≤ bohrRank Λ := le_max_right _ _
  nlinarith [mul_le_mul_of_nonneg_left hn (show (0:ℝ) ≤ 2*Λ.card by positivity)]

/-- A radius is regular if relative dilation by u changes the cardinality by
at most 2048*d*|u| in relative terms whenever that bound is at most 1. -/
def BohrRegular (Λ : Finset (G →* ℂ)) (r : ℝ) : Prop :=
  0 < r ∧ ∀ u : ℝ, 2048 * bohrRank Λ * |u| ≤ 1 →
    |((bohr Λ ((1+u)*r)).ncard : ℝ) - ((bohr Λ r).ncard : ℝ)| ≤
      2048 * bohrRank Λ * |u| * ((bohr Λ r).ncard : ℝ)

theorem regular_count_of_log_oscillation {a b v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hv : 0 ≤ v) (hv' : 2*v ≤ 1)
    (hlog : |Real.log b - Real.log a| ≤ v) :
    |b-a| ≤ 2*v*a := by
  have hupper : b ≤ (1+2*v)*a := by
    have hu : Real.exp v ≤ 1 + 2*v := by
      refine (Real.exp_bound_div_one_sub_of_interval hv (by linarith)).trans ?_
      rw [div_le_iff₀ (by linarith : 0 < 1-v)]
      nlinarith [mul_nonneg hv (show 0 ≤ 1-2*v by linarith)]
    have he := Real.exp_le_exp.mpr (abs_le.mp hlog).2
    rw [Real.exp_sub, Real.exp_log hb, Real.exp_log ha] at he
    exact (div_le_iff₀ ha).mp (he.trans hu)
  have hlower : (1-v)*a ≤ b := by
    have he := Real.exp_le_exp.mpr (abs_le.mp hlog).1
    rw [Real.exp_sub, Real.exp_log hb, Real.exp_log ha] at he
    exact (le_div_iff₀ ha).mp (le_trans (by linarith [Real.add_one_le_exp (-v)]) he)
  exact abs_le.mpr ⟨by nlinarith [mul_nonneg hv ha.le], by nlinarith⟩

/-- An actual regular scale exists in the central subinterval of [r/2,r],
uniformly in the size of the finite group. -/
theorem bohr_regularize (Λ : Finset (G →* ℂ)) {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ Icc (5/8:ℝ) (7/8), BohrRegular Λ (x*r) := by
  let f : ℝ → ℝ := fun x => Real.log ((bohr Λ (x*r)).ncard : ℝ)
  have hd : 0 < bohrRank Λ := lt_of_lt_of_le zero_lt_one (one_le_bohrRank _)
  have hf : MonotoneOn f (Icc (1/2) 1) := by
    intro x hx y _ hxy
    have hxp : 0 ≤ x := by linarith [hx.1]
    apply Real.log_le_log (bohr_card_pos Λ (mul_nonneg hxp hr.le))
    exact_mod_cast (ncard_le_ncard (bohr_mono_radius (Λ := Λ)
      (mul_le_mul_of_nonneg_right hxy hr.le)))
  have hb : f 1 - f (1/2) ≤ 16*bohrRank Λ := by
    dsimp [f]
    rw [one_mul, one_div, inv_mul_eq_div]
    exact bohr_log_doubling _ hr
  obtain ⟨x,hx,hosc⟩ := exists_regular_level f hf hd hb
  have hx₀ : 0 < x := by linarith [hx.1]
  have hx₁ : x ≤ 1 := by linarith [hx.2]
  refine ⟨x,hx,mul_pos hx₀ hr,?_⟩
  intro u hu
  by_cases hu₀ : u = 0
  · simp [hu₀]
  have ha := abs_pos.mpr hu₀
  have hm := mul_le_mul_of_nonneg_right (one_le_bohrRank Λ) ha.le
  have hsize : |u| ≤ 1/8 := by nlinarith
  have hx' : x ∈ Icc (1/2:ℝ) 1 := ⟨by linarith [hx.1], hx₁⟩
  have hplus : x+|u| ∈ Icc (1/2:ℝ) 1 :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hminus : x-|u| ∈ Icc (1/2:ℝ) 1 :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hbound : |u*x| ≤ |u| := by
    rw [abs_mul, abs_of_pos hx₀]
    exact mul_le_of_le_one_right ha.le hx₁
  have hy₀ : x-|u| ≤ (1+u)*x := by linarith [(abs_le.mp hbound).1]
  have hy₁ : (1+u)*x ≤ x+|u| := by linarith [(abs_le.mp hbound).2]
  have hy : (1+u)*x ∈ Icc (1/2:ℝ) 1 := ⟨hminus.1.trans hy₀,hy₁.trans hplus.2⟩
  have hosc' := hosc |u| ha hsize
  have diff : |f ((1+u)*x) - f x| ≤ 1024 * bohrRank Λ * |u| := by
    have h1 := hf hminus hx' (by linarith)
    have h2 := hf hx' hplus (by linarith)
    have h3 := hf hminus hy hy₀
    have h4 := hf hy hplus hy₁
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← mul_assoc (1+u) x r]
  have hyp : 0 ≤ (1+u)*x := by linarith [hy.1]
  have h := regular_count_of_log_oscillation (bohr_card_pos Λ (mul_pos hx₀ hr).le)
    (bohr_card_pos Λ (mul_nonneg hyp hr.le)) (by positivity : 0 ≤ 1024 * bohrRank Λ * |u|)
    (by linarith) diff
  convert h using 1
  ring

theorem bohr_two (Λ : Finset (G →* ℂ)) : bohr Λ 2 = univ := by
  apply Set.eq_univ_of_forall
  intro x γ _
  have h := norm_sub_le (1:ℂ) (γ x)
  rw [norm_one, finite_char_norm_one] at h
  exact h.trans (by norm_num)

theorem bohr_absolute_volume (Λ : Finset (G →* ℂ)) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2) :
    (r/10) ^ (2*Λ.card) * (Nat.card G : ℝ) ≤ ((bohr Λ r).ncard : ℝ) := by
  have hc := bohr_relative_volume Λ (r := 2) (t := r/2)
    (by norm_num) (by positivity) (by linarith)
  rw [bohr_two, Set.ncard_univ, show r/2/5 = r/10 by ring, show r/2*2 = r by ring] at hc
  exact hc

end Erdos160

#print axioms Erdos160.bohr_relative_volume
#print axioms Erdos160.exists_regular_level
#print axioms Erdos160.bohr_regularize
#print axioms Erdos160.bohr_absolute_volume
