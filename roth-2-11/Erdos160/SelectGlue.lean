module

public import Erdos160.Seed
public import Erdos160.PreparedNested
public import Erdos160.PhaseRegimes

/-!
# Compose the initial analytic step with the multilevel phase control
-/

@[expose] public section

namespace E160.Audit

open Finset Erdos160 Erdos160.PhasePolicy Real
open scoped BigOperators

noncomputable section

variable {n : ℕ} [NeZero n] {A : Finset (ZMod n)} {x : Region n}

theorem init_to_selected (hA : A.Nonempty) (hsub : A ⊆ x.B)
    (hf : ThreeAPFree (↑A : Set (ZMod n))) (hodd : Odd n)
    {L : ℕ} (hL : (10:ℝ)^16 ≤ L) (hloss : log (2 / density A x.B) ≤ L) :
    Outcome L x A ∨ ∃ (q : InitialPrepared x A) (p : PreparedNested q L),
      Selected q.A' p.D p.H q.alpha L := by
  have hL5' : (5:ℝ) ≤ L := by linarith [(show (5:ℝ) ≤ 10^16 by norm_num)]
  have hL5 : 5 ≤ L := by exact_mod_cast hL5'
  rcases initial_split hA hsub hf (show (1:ℝ) ≤ L by linarith) with ho | hq
  · exact Or.inl ho
  obtain ⟨q⟩ := hq
  obtain ⟨p⟩ := q.nested hodd (show 1 ≤ L by omega)
  obtain ⟨z,hlegal,hcost,hmean⟩ := prepared_ordered_seed q hA hodd hL5 hloss p.nested.hzero
    p.nested.hH₀ p.nested.large p.nested.regular.1.le p.small p.hHS
  exact Or.inr ⟨q,p,select q.nonempty q.alpha_pos hL
    ((q.alpha_loss hA hloss).trans (by linarith)) p.hbuf hlegal hcost hmean⟩

end
end E160.Audit

#print axioms E160.Audit.init_to_selected
