module

public import Erdos160.PreparedNested
public import Erdos160.PhaseRegimes
public import Erdos160.PhaseWitness
public import Erdos160.SamplerScales
public import Erdos160.RegimeOutcome

/-!
# Discharging the three selected exits

Only the pair from the selected phase is used. It supplies both
self-energies and all ten shifts for a single spectral witness.  The
cardinality and logarithmic costs concern the same shift set X and
side W₁ used by the direct and sparse routes, respectively.
-/

@[expose] public section

namespace E160.Audit

open Finset Erdos160 Erdos160.PhasePolicy Real

noncomputable section

variable {n L : ℕ} [NeZero n] {A : Finset (ZMod n)} {x : Region n}

/-- Convert the actual output of a phase, not a separately postulated
spectral witness, to the common interface for all three regimes. -/
theorem regime_input_of_ready (hL : (10:ℝ)^16 ≤ L) (hq : InitialPrepared x A)
    (p : PreparedNested hq L) {q i : ℕ} {v budget η b : ℝ} {W : Pair (ZMod n)}
    (hi : i < L) (hb : 1 ≤ b) (hq' : 1 ≤ q) (hv : 15 ≤ v)
    (hbudget : budget ≤ 10^6 * (L:ℝ)^2) (h : Ready hq.A' p.D p.H hq.alpha q v budget η i b W) :
    ∃ X, RegimeInput x A hq.A' hq.B₁ W.1 W.2 X p.Λ p.u p.z L b (sampleCount v) := by
  have ha : A.Nonempty := by
    obtain ⟨w,hw⟩ := hq.nonempty
    exact ⟨_,hq.shifted w hw⟩
  have hB : hq.B₁.Nonempty := hq.nonempty.mono hq.subset
  obtain ⟨X,hX,hw,hxc,hU,huc⟩ :=
    Ready.nested_witness (B:=hq.B₁) h hq.nonempty hB hb hq' hv p.nested (PreparedNested.index hi)
  refine ⟨X,hL,ha,⟨hq.z,hq.shifted⟩,hq.mass₁,p.rank,p.nested.regular,p.nested.regular₀,
    p.u_le_one,p.z_le_one,p.radius.2,p.radius.1,hX,hw,?_,hU,?_⟩
  · exact hxc.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg (sampleCount v))) _)
  · exact huc.trans (add_le_add_right hbudget _)

/-- Closing the local dichotomy from a selected phase. All sample
ceilings, self-energies, width estimates, rank and radius budgets are
discharged before returning the outcome. -/
theorem outcome_of_selected (hL : (10:ℝ)^16 ≤ L) (hq : InitialPrepared x A)
    (p : PreparedNested hq L) (s : Selected hq.A' p.D p.H hq.alpha L) : Outcome L x A := by
  obtain ⟨hq₁,hq₂,hv₁,hv₂,hv₃,hm₁,hm₂,hm₃⟩ := sampler_scales hL
  obtain ⟨_,_,hR₁,hR₂⟩ := threshold_lower hL
  have hbudget : 768*(L:ℝ)^2 ≤ 10^6*(L:ℝ)^2 := by linarith only [sq_nonneg (L:ℝ)]
  cases s with
  | low hi hb h =>
    obtain ⟨X,hr⟩ := regime_input_of_ready hL hq p hi (by linarith only [hb]) hq₁ hv₁ hbudget h
    exact hr.first hb hm₁
  | mid hi hb h =>
    obtain ⟨X,hr⟩ := regime_input_of_ready hL hq p hi (by linarith only [hb,hR₁]) hq₂ hv₂ hbudget h
    exact hr.second hb hm₂
  | heavy hi hb h =>
    obtain ⟨X,hr⟩ := regime_input_of_ready hL hq p hi (by linarith only [hb,hR₂]) le_rfl hv₃ le_rfl h
    exact hr.heavy hb hm₃

end
end E160.Audit

#print axioms E160.Audit.regime_input_of_ready
#print axioms E160.Audit.outcome_of_selected
