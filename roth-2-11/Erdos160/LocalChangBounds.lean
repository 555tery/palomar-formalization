module

public import Erdos160.ChangGeometry
public import Erdos160.LocalChang
/-!
# Local Chang lemma with a quantitative regular Bohr refinement

A finite set S of complex characters large on Y is controlled by one
regular Bohr neighborhood. The original frequencies are retained, the
rank increment is at most ⌈8 θ⁻² log (4/ξ)⌉, and we give an explicit
radius bound. Here ξ can be any positive lower bound on local density.
-/
@[expose] public section

namespace Erdos160

open Finset

variable {G : Type*} [CommGroup G] [Finite G]

theorem local_chang_bohr {Λ : Finset (G →* ℂ)} {r θ τ ξ : ℝ} {Y : Finset G} {t : ℕ}
    (S : Finset (G →* ℂ)) (h : BohrRegular Λ r) (hr : r ≤ 1) (hY : Y ⊆ bohrFin Λ r)
    (hξ : 0 < ξ) (hden : ξ * (bohrFin Λ r).card ≤ Y.card)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (ht : 8/θ^2 * Real.log (4/ξ) ≤ (t:ℝ))
    (hspec : ∀ γ ∈ S, (Y.card : ℝ) * θ ≤ ‖∑ x ∈ Y, γ x‖) :
    ∃ (Λ' : Finset (G →* ℂ)) (r' : ℝ), Λ ⊆ Λ' ∧ Λ'.card ≤ Λ.card + t ∧
      BohrRegular Λ' r' ∧ r' ≤ r ∧ τ*r/(134217728*(bohrRank Λ)^2*t) ≤ r' ∧
      bohrFin Λ' r' ⊆ bohrFin Λ r ∧ ∀ x ∈ bohrFin Λ' r', ∀ γ ∈ S, ‖1-γ x‖ ≤ τ := by
  have hc : 0 < ((bohrFin Λ r).card : ℝ) := by
    rw [card_bohrFin]; exact bohr_card_pos Λ h.1.le
  have hY' : Y.Nonempty := card_pos.mp (by exact_mod_cast (mul_pos hξ hc).trans_le hden)
  have hξ' : ξ ≤ 1 := by
    apply le_of_mul_le_mul_right _ hc
    rw [one_mul]
    exact hden.trans (by exact_mod_cast card_le_card hY)
  have ht' : 0 < t := by
    have hl := Real.log_pos ((lt_div_iff₀ hξ).mpr (by linarith : 1 * ξ < 4))
    exact_mod_cast (mul_pos (by positivity : 0 < 8/θ^2) hl).trans_le ht
  obtain ⟨ρ,O,hreg,hlo,hhi,hO,hξO⟩ := chang_input h ht' hξ hY hden
  have hD : (bohrFin Λ ρ).Nonempty := ⟨1, mem_bohrFin.mpr (bohr_one hreg.1.le)⟩
  obtain ⟨Γ,_,hcard,he⟩ := LocalChang.local_chang S ξ τ t hY' hD hθ hθ' hξ hξ' hτ.le ht
    (fun _ _ => finite_char_norm_one _) hspec hO hξO
  exact chang_refine h.1 hr hτ hτ' ht' hreg hlo hhi hcard he

end Erdos160

#print axioms Erdos160.local_chang_bohr
