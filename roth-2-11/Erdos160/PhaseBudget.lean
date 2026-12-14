module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic

/-!
# One multilevel expansion: local budget

Scalar budget and exact exponential inequalities used in §3. These
statements do not prove the entire multilevel phase or density increment.
-/

@[expose] public section

namespace Erdos160

theorem exp_neg_le_one_sub_half {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp (-x) ≤ 1 - x / 2 := by
  have he : 1 + x ≤ Real.exp x := by simpa [add_comm] using Real.add_one_le_exp x
  have hp : 0 ≤ 1 - x / 2 := by linarith
  have hh : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hpoly : 1 ≤ (1 - x / 2) * (1 + x) := by
    nlinarith [mul_nonneg hx (sub_nonneg.mpr h1)]
  exact le_of_mul_le_mul_right (show Real.exp (-x) * Real.exp x ≤ (1 - x / 2) * Real.exp x by
    rw [hh]
    exact hpoly.trans (mul_le_mul_of_nonneg_left he hp)) (Real.exp_pos _)

theorem one_expansion_mean {q s : ℝ} (hq : 60 ≤ q) (hs : 1 ≤ s) :
    Real.exp (-100 * s / q) ≤ (1 - 4/q) * Real.exp (-s/q) * (1 - 30/q) := by
  have hqp : 0 < q := by linarith
  have ha := exp_neg_le_one_sub_half (show 0 ≤ (8:ℝ)/q by positivity)
    (show (8:ℝ)/q ≤ 1 by rw [div_le_one hqp]; linarith)
  have hc := exp_neg_le_one_sub_half (show 0 ≤ (60:ℝ)/q by positivity)
    (show (60:ℝ)/q ≤ 1 by rwa [div_le_one hqp])
  have ha' : Real.exp (-(8/q)) ≤ 1 - 4/q := by
    convert ha using 1; ring
  have hc' : Real.exp (-(60/q)) ≤ 1 - 30/q := by
    convert hc using 1; ring
  have hcombine :
      Real.exp (-(8/q)) * Real.exp (-s/q) * Real.exp (-(60/q)) ≤
      (1 - 4/q) * Real.exp (-s/q) * (1 - 30/q) := by
    exact mul_le_mul (mul_le_mul_of_nonneg_right ha' (Real.exp_pos _).le) hc' (Real.exp_pos _).le
      (mul_nonneg ((Real.exp_pos _).le.trans ha') (Real.exp_pos _).le)
  calc
    Real.exp (-100*s/q) ≤ Real.exp (-(8/q) + (-s/q) + (-(60/q))) := by
      apply Real.exp_le_exp.mpr
      rw [show -(8/q) + (-s/q) + (-(60/q)) = (-8 - s - 60) / q by ring]
      exact div_le_div_of_nonneg_right (by linarith) hqp.le
    _ ≤ _ := by simpa only [Real.exp_add] using hcombine

theorem expansion_total_cost {oldU oldV newU newV v s w : ℝ}
    (hv : 0 ≤ v) (hs : 1 ≤ s) (hw : w ≤ v/8)
    (hu : newU ≤ oldU - v*s + w) (hV : newV ≤ oldV+w) :
    newU + newV ≤ oldU + oldV - v*s/2 := by
  nlinarith [mul_nonneg hv (sub_nonneg.mpr hs)]

theorem phase_retains_mean {q σ : ℝ}
    (hq : 0 < q) (hσ : σ ≤ q / 20000) :
    (199 / 200 : ℝ) ≤ Real.exp (-100 * σ / q) := by
  have h₁ := Real.add_one_le_exp (-100 * σ / q)
  have h₂ : -(1/200:ℝ) ≤ -100 * σ / q := by
    rw [le_div_iff₀ hq]
    linarith
  linarith


/-- Per-phase invariant: the max rises by at most one sifting cost above
its value at phase entry. The more expensive side is expanded. -/
theorem phase_max_invariant {F w A B newA newB drop : ℝ}
    (hordered : B ≤ A) (hsum : A+B ≤ 2*F) (hmax : A ≤ F+w)
    (hdrop : w ≤ drop) (ha : newA ≤ A-drop+w) (hb : newB ≤ B+w) :
    max newA newB ≤ F+w := by
  apply max_le
  · linarith
  · linarith

/-- Telescoping cost inequality gives the cumulative phase constraint. -/
theorem phase_sum_cap {total v oldCost finalCost F : ℝ}
    (hv : 0 < v) (ho : oldCost ≤ 2*F) (hf : 0 ≤ finalCost)
    (hchain : finalCost ≤ oldCost-v*total/2) :
    total ≤ 4*F/v := by
  rw [le_div_iff₀ hv]
  nlinarith

end Erdos160

#print axioms Erdos160.one_expansion_mean
#print axioms Erdos160.expansion_total_cost
#print axioms Erdos160.phase_retains_mean
#print axioms Erdos160.phase_max_invariant
#print axioms Erdos160.phase_sum_cap
