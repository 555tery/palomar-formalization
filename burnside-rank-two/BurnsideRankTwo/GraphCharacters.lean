module

public import BurnsideRankTwo.CycleGenerators
public import Mathlib

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088
open scoped BigOperators

variable {D R : Type} [Group D] [CommRing R]

def charEdgeEval (χ : D →* R) : Edges D 2 →+ (R × R) :=
  FreeAbelianGroup.lift fun z => if z.2 = 0 then (χ z.1, 0) else (0, χ z.1)

def charVertexEval (χ : D →* R) : FreeAbelianGroup D →+ R :=
  FreeAbelianGroup.lift χ

def pairScale (a : R) (v : R × R) : R × R := (a*v.1,a*v.2)

theorem pairScale_zero (v : R×R) : pairScale 0 v = 0 := by
  apply Prod.ext <;> simp [pairScale]

theorem char_boundary_eval (p : Words 2 →* D) (χ : D →* R) (e : Edges D 2) :
    charVertexEval χ (edgeBoundary p e) =
      (χ (p (FreeGroup.of 0)) - 1) * (charEdgeEval χ e).1 +
      (χ (p (FreeGroup.of 1)) - 1) * (charEdgeEval χ e).2 := by
  induction e using FreeAbelianGroup.induction_on with
  | zero => simp
  | of z =>
    obtain ⟨a,i⟩ := z
    fin_cases i <;>
      simp [charVertexEval, charEdgeEval, edgeBoundary, FreeAbelianGroup.lift_apply_of] <;> ring
  | neg z hz =>
    simp only [map_neg, Prod.fst_neg, Prod.snd_neg, hz]
    ring
  | add x y hx hy =>
    simp only [map_add, Prod.fst_add, Prod.snd_add, hx, hy]
    ring

theorem char_shift_eval (χ : D →* R) (t : D) (e : Edges D 2) :
    charEdgeEval χ (shiftEdges t e) = pairScale (χ t) (charEdgeEval χ e) := by
  induction e using FreeAbelianGroup.induction_on with
  | zero => simp [pairScale]; rfl
  | of z =>
    obtain ⟨a,i⟩ := z
    fin_cases i <;>
      simp [shiftEdges, charEdgeEval, pairScale, FreeAbelianGroup.lift_apply_of]
  | neg z hz =>
    simp [pairScale, hz]
  | add x y hx hy =>
    simp [pairScale, hx, hy, mul_add]

theorem charTrace_shift (p : Words 2 →* D) (χ : D →* R) (t : D) (w : Words 2) :
    C p (charEdgeEval χ) t w = pairScale (χ t) (C p (charEdgeEval χ) 1 w) := by
  have he := char_shift_eval χ t ((trace p w).cost 1)
  rw [shift_trace, mul_one] at he
  exact he

theorem charPower_eval (p : Words 2 →* D) (χ : D →* R) (t : D) (w : Words 2) (n : ℕ) :
    C p (charEdgeEval χ) t (w^n) =
      pairScale (χ t * (∑ j ∈ Finset.range n, χ (p w)^j)) (C p (charEdgeEval χ) 1 w) := by
  rw [cpow]
  calc
    _ = ∑ j ∈ Finset.range n,
        pairScale (χ t * χ (p w)^j) (C p (charEdgeEval χ) 1 w) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [charTrace_shift, map_mul, map_pow]
    _ = _ := by
      apply Prod.ext
      · change (AddMonoidHom.fst R R) (∑ j ∈ Finset.range n, _) = _
        rw [map_sum]
        simp [pairScale, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      · change (AddMonoidHom.snd R R) (∑ j ∈ Finset.range n, _) = _
        rw [map_sum]
        simp [pairScale, Finset.sum_mul, Finset.mul_sum, mul_assoc]

theorem charNorm_sum_apply (t g : D) (n : ℕ) (e : Edges D 2) :
    translatedNorm t g n e = ∑ j ∈ Finset.range n, shiftEdges (t*g^j) e := by
  induction n with
  | zero => simp [translatedNorm]
  | succ n ih =>
    unfold translatedNorm at ih ⊢
    simp only [Finset.sum_range_succ, AddMonoidHom.add_apply, ih]

theorem charNorm_eval (χ : D →* R) (t g : D) (n : ℕ) (e : Edges D 2) :
    charEdgeEval χ (translatedNorm t g n e) =
      pairScale (χ t * (∑ j ∈ Finset.range n, χ g^j)) (charEdgeEval χ e) := by
  rw [charNorm_sum_apply, map_sum]
  calc
    _ = ∑ j ∈ Finset.range n, pairScale (χ t * χ g^j) (charEdgeEval χ e) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [char_shift_eval, map_mul, map_pow]
    _ = _ := by
      apply Prod.ext
      · change (AddMonoidHom.fst R R) (∑ j ∈ Finset.range n, _) = _
        rw [map_sum]
        simp [pairScale, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      · change (AddMonoidHom.snd R R) (∑ j ∈ Finset.range n, _) = _
        rw [map_sum]
        simp [pairScale, Finset.sum_mul, Finset.mul_sum, mul_assoc]

theorem geom_mul_sub_one (z : R) (n : ℕ) :
    (∑ j ∈ Finset.range n, z^j) * (z-1) = z^n-1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    ring

theorem domain_root_norm [IsDomain R] [DecidableEq R] (z : R) (n : ℕ) (hz : z^n = 1) :
    (∑ j ∈ Finset.range n, z^j) = if z = 1 then (n : R) else 0 := by
  classical
  by_cases he : z = 1
  · simp [he]
  · rw [if_neg he]
    have h := geom_mul_sub_one z n
    rw [hz, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr he)

theorem charTrace_boundary (p : Words 2 →* D) (χ : D →* R) (t : D) (w : Words 2) :
    (χ (p (FreeGroup.of 0))-1) * (C p (charEdgeEval χ) t w).1 +
    (χ (p (FreeGroup.of 1))-1) * (C p (charEdgeEval χ) t w).2 =
    χ (t * p w)-χ t := by
  unfold C
  rw [← char_boundary_eval]
  change charVertexEval χ (C p (edgeBoundary p) t w) = _
  rw [trace_boundary p t w]
  simp [charVertexEval, FreeAbelianGroup.lift_apply_of]

theorem charTrace_gen (p : Words 2 →* D) (χ : D →* R) (t : D) :
    C p (charEdgeEval χ) t (FreeGroup.of 0) = (χ t, 0) ∧
    C p (charEdgeEval χ) t (FreeGroup.of 1) = (0, χ t) := by
  constructor <;> simp [cgen, charEdgeEval, FreeAbelianGroup.lift_apply_of]

theorem charTrace_power_x_snd_zero (p : Words 2 →* D) (χ : D →* R) (t : D) (r : ℕ) :
    (C p (charEdgeEval χ) t ((FreeGroup.of (0 : Fin 2))^r)).2 = 0 := by
  rw [charPower_eval]
  simp [pairScale, (charTrace_gen p χ 1).1]

theorem charTrace_power_y_fst_zero (p : Words 2 →* D) (χ : D →* R) (t : D) (r : ℕ) :
    (C p (charEdgeEval χ) t ((FreeGroup.of (1 : Fin 2))^r)).1 = 0 := by
  rw [charPower_eval]
  simp [pairScale, (charTrace_gen p χ 1).2]

theorem charTrace_slope_fst_one (p : Words 2 →* D) (χ : D →* R) (r : ℕ) :
    (C p (charEdgeEval χ) 1 (FreeGroup.of 0 * (FreeGroup.of 1)^r)).1 = 1 := by
  rw [cmul]
  simp [(charTrace_gen p χ 1).1, charTrace_power_y_fst_zero]

theorem charTrace_vertical_snd_one (p : Words 2 →* D) (χ : D →* R) (r : ℕ) :
    (C p (charEdgeEval χ) 1 (FreeGroup.of 1 * (FreeGroup.of 0)^r)).2 = 1 := by
  rw [cmul]
  simp [(charTrace_gen p χ 1).2, charTrace_power_x_snd_zero]

theorem char_cycle_generator_first [IsDomain R] (a b : R) (hb : b ≠ 0)
    (v : R × R) (h1 : v.1 = 1) (hv : a*v.1+b*v.2=0)
    (w : R × R) (hw : a*w.1+b*w.2=0) :
    w = pairScale w.1 v := by
  apply Prod.ext
  · simp [pairScale, h1]
  · change w.2 = w.1*v.2
    rw [h1, mul_one] at hv
    exact mul_left_cancel₀ hb (by linear_combination hw - w.1*hv)

theorem char_cycle_generator_second [IsDomain R] (a b : R) (ha : a ≠ 0)
    (v : R × R) (h2 : v.2 = 1) (hv : a*v.1+b*v.2=0)
    (w : R × R) (hw : a*w.1+b*w.2=0) :
    w = pairScale w.2 v := by
  apply Prod.ext
  · change w.1 = w.2*v.1
    rw [h2, mul_one] at hv
    exact mul_left_cancel₀ ha (by linear_combination hw - w.2*hv)
  · simp [pairScale, h2]

end BurnsideRankTwo
