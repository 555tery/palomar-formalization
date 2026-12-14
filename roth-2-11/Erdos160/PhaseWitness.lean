module

public import Erdos160.PhaseSmoothing
public import Erdos160.FourierBands
public import Erdos160.LocalBudgets
public import Erdos160.NestedBohr

/-!
# Real phase data to a cyclic Fourier witness

The phase's φ threshold is converted to the very same shifted mean used by
the mixed-band peak theorem. The shift set X and the first side W₁ are
measured relative to D₀ and D respectively; these are different scales.
-/

@[expose] public section

noncomputable section

namespace Erdos160.PhasePolicy

open Finset Real

variable {G : Type*}

theorem log_cost_bound {D U : Finset G} (hD : D.Nonempty) (hU : U.Nonempty) {K : ℝ}
    (h : cost D U ≤ K) :
    -log ((U.card:ℝ) / D.card) ≤ K ∧ log (4 / ((U.card:ℝ) / D.card)) ≤ 2 + K := by
  have pD := real_card_pos hD
  have pU := real_card_pos hU
  have h2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have he : log (4:ℝ) = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num
  have ht := log_le_log pD (show (D.card:ℝ) ≤ 2 * D.card by linarith)
  unfold cost at h
  rw [log_div (by norm_num : (4:ℝ) ≠ 0) (by positivity), log_div pU.ne' pD.ne']
  constructor <;> linarith

theorem log_shift_bound {D D₀ V X : Finset G} {m : ℕ} (hD : D.Nonempty)
    (hD₀ : D₀.Nonempty) (hV : V.Nonempty) (hX : X.Nonempty) {K : ℝ}
    (h : cost D V ≤ K) (hsize : V.card^m * D₀.card ≤ 2 * X.card * D.card^m) :
    log (4 / ((X.card:ℝ) / D₀.card)) ≤ 3 + (m:ℝ) * K := by
  have pD := real_card_pos hD
  have pD₀ := real_card_pos hD₀
  have pV := real_card_pos hV
  have pX := real_card_pos hX
  have hc : (1/2:ℝ) * ((V.card:ℝ) / D.card)^m ≤ (X.card:ℝ)/D₀.card := by
    rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) pD₀]
    have hs : (V.card:ℝ)^m * D₀.card ≤ 2 * X.card * (D.card:ℝ)^m := by exact_mod_cast hsize
    linarith only [hs]
  have h8 : log (8:ℝ) ≤ 3 := by
    rw [show (8:ℝ) = 2^3 by norm_num, log_pow]
    push_cast
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hw := mul_le_mul_of_nonneg_left (log_cost_bound hD hV h).1 (Nat.cast_nonneg m)
  exact (collision_log_bound (div_pos pX pD₀) (div_pos pV pD) hc).trans (by linarith)

variable {N : ℕ} [NeZero N]
variable {A B D D₀ : Finset (ZMod N)} {H : ℕ → Finset (ZMod N)}
    {b v budget η : ℝ} {q i : ℕ} {W : Pair (ZMod N)}

/-- Both local-spectrum budget inputs refer to the same concrete witness. -/
theorem Ready.witness (h : Ready A D H ((A.card:ℝ) / B.card) q v budget η i b W)
    (hA : A.Nonempty) (hB : B.Nonempty) (hD : D.Nonempty) (hD₀ : D₀.Nonempty)
    (hb : 1 ≤ b) (hq : 1 ≤ q) (hv : 15 ≤ v) (hHD : H i ⊆ D)
    (hstay : ∀ y ∈ H i, ∀ t ∈ D₀, y+t ∈ D)
    (hbuf : ∀ j : ℕ, j ≤ 10 → ∀ u w : Fin j → ZMod N, (∀ k, u k ∈ D₀) →
      (∀ k, w k ∈ D₀) → ∀ x ∈ H i, x + ∑ k, (u k-w k) ∈ H (i+1)) :
    ∃ X : Finset (ZMod N), X ⊆ D₀ ∧ Bands.Witness A B W.1 W.2 X b ∧
      log (4 / ((X.card:ℝ) / D₀.card)) ≤ 3 + (sampleCount v:ℝ)*budget ∧
      W.1 ⊆ D ∧ log (4 / ((W.1.card:ℝ) / D.card)) ≤ 2 + budget := by
  have ha := div_pos (real_card_pos hA) (real_card_pos hB)
  obtain ⟨X,hX,hXn,hsize,hshift⟩ :=
    h.tenfold hD hD₀ ha (zero_le_one.trans hb) hq hv hstay hbuf
  refine ⟨X,hX,?_,log_shift_bound hD hD₀ h.hW₂ hXn h.hcost₂ hsize,
    h.hsub₁.trans hHD, (log_cost_bound hD h.hW₁ h.hcost₁).2⟩
  apply Bands.of_shifts hA hB h.hW₁ h.hW₂ hXn hb h.hself₁ h.hself₂
  intro r s
  rw [← sum_div, le_div_iff₀ (real_card_pos h.hW₂), mul_assoc _ (W.1.card:ℝ)]
  simp only [Bands.value_diff hA hB]
  exact hshift r s

/-- Instantiation on the regular nested sets. The buffer only has to be
available up to index L; no further extension of the geometry is required. -/
theorem Ready.nested_witness {Λ : Finset (Multiplicative (ZMod N) →* ℂ)}
    {r u z : ℝ} {L : ℕ}
    (h : Ready A (cyclicBohr Λ u) H ((A.card:ℝ) / B.card) q v budget η i b W)
    (hA : A.Nonempty) (hB : B.Nonempty) (hb : 1 ≤ b) (hq : 1 ≤ q) (hv : 15 ≤ v)
    (hgeo : NestedBohr Λ r L u z H) (hi : i < L) :
    ∃ X : Finset (ZMod N), X ⊆ cyclicBohr Λ z ∧ Bands.Witness A B W.1 W.2 X b ∧
      log (4 / ((X.card:ℝ) / (cyclicBohr Λ z).card)) ≤ 3 + (sampleCount v:ℝ)*budget ∧
      W.1 ⊆ cyclicBohr Λ u ∧
      log (4 / ((W.1.card:ℝ) / (cyclicBohr Λ u).card)) ≤ 2 + budget :=
  h.witness hA hB (cyclicBohr_nonempty Λ hgeo.regular.1.le)
    (cyclicBohr_nonempty Λ hgeo.regular₀.1.le) hb hq hv (hgeo.inside i hi.le)
    (hgeo.stay hi) (hgeo.tuple_buffer hi)

end Erdos160.PhasePolicy

#print axioms Erdos160.PhasePolicy.Ready.witness
#print axioms Erdos160.PhasePolicy.Ready.nested_witness
