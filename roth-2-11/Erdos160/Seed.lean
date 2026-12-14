module

public import Erdos160.InitialPairGlue
public import Erdos160.PhasePolicy

/-!
# Initial sifting costs and legal starting pair
-/

@[expose] public section

namespace E160.Audit

open Finset Erdos160 Erdos160.PhasePolicy Real
open scoped BigOperators

noncomputable section

variable {n : ℕ} [NeZero n] {A : Finset (ZMod n)} {x : Region n}

theorem prepared_log_cost (P : InitialPrepared x A) (hA : A.Nonempty)
    {L : ℝ} (hL : 0 ≤ L) (hloss : log (2 / density A x.B) ≤ L) :
    0 < density P.A' (cyclicBohr x.Λ P.r) ∧
      -log (density P.A' (cyclicBohr x.Λ P.r)) ≤ 2*L := by
  let a := density P.A' (cyclicBohr x.Λ P.r)
  have hα := x.density_pos hA
  have hh := exp_le_exp.mpr hloss
  rw [exp_log (by positivity : 0 < 2/density A x.B)] at hh
  have hα' : 2 * exp (-L) ≤ density A x.B := by
    rw [exp_neg]
    apply (mul_inv_le_iff₀ (exp_pos _)).mpr
    exact (div_le_iff₀ hα).mp hh |>.trans_eq (mul_comm _ _)
  have he : exp (-L) ≤ a := by
    have hh := mul_le_mul_of_nonneg_left hα' (show (0:ℝ) ≤ 9999/10000 by norm_num)
    have h := P.mass₁
    linarith only [hh,h,(exp_pos (-L)).le]
  have ha := (exp_pos _).trans_le he
  refine ⟨ha,?_⟩
  have hl := log_le_log (exp_pos _) he
  rw [log_exp] at hl
  linarith

theorem prepared_ordered_seed (P : InitialPrepared x A) (hA : A.Nonempty)
    (hodd : Odd n) {L : ℕ} (hL : 5 ≤ L) (hloss : log (2 / density A x.B) ≤ L)
    {D : Finset (ZMod n)} {H : ℕ → Finset (ZMod n)}
    (hH : (H 0).Nonempty) (hHD : H 0 ⊆ D)
    (hLarge : (99/100:ℝ) * D.card ≤ (H 0).card)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ initialScale x.d * P.s)
    (hHS : H 0 ⊆ doubled (cyclicBohr x.Λ u)) :
    let a := density P.A' (cyclicBohr x.Λ P.r)
    ∃ z, legal D H 0 z ∧ cost D z.1 ≤ 256*(L:ℝ)^2 ∧
      21/20 ≤ mean P.A' a z.1 z.2 := by
  obtain ⟨U,V,hUV,he⟩ := initial_pair_prepared P hA hodd hL hloss hH hu hu' hHS
  obtain ⟨hU,hV,hUn,hVn,hUsize,hVsize⟩ := hUV
  have hL0 : 0 ≤ (L:ℝ) := Nat.cast_nonneg _
  have hL5 : 5 ≤ (L:ℝ) := by exact_mod_cast hL
  obtain ⟨ha,hlog⟩ := prepared_log_cost P hA hL0 hloss
  have hcostH : cost D (H 0) ≤ 2 := by
    rw [cost_explicit (hH.mono hHD) hH]
    have hh : 2 * (D.card:ℝ) / (H 0).card ≤ 3 := by
      rw [div_le_iff₀ (real_card_pos hH)]
      linarith [(show (0:ℝ) ≤ (D.card:ℝ) from Nat.cast_nonneg _)]
    have hp : (0:ℝ) < 2*(D.card:ℝ)/(H 0).card :=
      div_pos (mul_pos (by norm_num) (real_card_pos (hH.mono hHD))) (real_card_pos hH)
    have hthree : log (3:ℝ) ≤ 2 := by
      linarith only [log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)]
    exact (log_le_log hp hh).trans hthree
  have hstep {W : Finset (ZMod n)}
      (hW : (density P.A' (cyclicBohr x.Λ P.r))^(32*L) / 4 * (H 0).card ≤ (W.card:ℝ)) :
      cost D W ≤ 256*(L:ℝ)^2 := by
    have h := cost_sift (D := D) hH ha hW
    push_cast at h
    have hm := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 32*(L:ℝ) by positivity)
    have h4 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
    nlinarith only [h,hm,h4,hcostH,hL5,mul_nonneg (show (0:ℝ)≤L by positivity) (sub_nonneg.mpr hL5)]
  have he' : (21/20:ℝ) ≤ mean P.A' (density P.A' (cyclicBohr x.Λ P.r)) U V := by
    exact (le_div_iff₀ (mul_pos (real_card_pos hUn) (real_card_pos hVn))).2 he
  exact ordered_initial hHD hUn hVn hU hV (hstep hUsize) (hstep hVsize) he'

end
end E160.Audit

#print axioms E160.Audit.prepared_ordered_seed
