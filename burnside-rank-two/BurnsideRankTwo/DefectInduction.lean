module

public import BurnsideRankTwo.RelativeGraphIndex

@[expose] public section

namespace BurnsideRankTwo

variable {E T L : Type*} [AddCommGroup E] [AddCommGroup T] [AddCommGroup L]

/-- The induction step of log 55 §3, in lattice form. The hypotheses are
the top-image saturation, periodic scalar descent, the lower contraction
consequence under defect zero, and the lift of F. None is asserted here
for the concrete Burnside lattices. -/
theorem simultaneous_defect_step
    (f : E →+ T) (tau : L →+ E)
    (S U K : AddSubgroup E) (D F : AddSubgroup L)
    (hSU : S ≤ U)
    (htop : U.map f ≤ S.map f)
    (hdesc : U ⊓ f.ker ≤ D.map tau)
    (hcontract : D ≤ F)
    (hlift : F.map tau ≤ S)
    (hperiodic : K ≤ f.ker)
    (hliftK : F.map tau ≤ K) :
    S = U ∧ S ⊓ K = F.map tau := by
  have hmap : D.map tau ≤ F.map tau := AddSubgroup.map_mono hcontract
  have hperiod : U ⊓ f.ker ≤ S := hdesc.trans (hmap.trans hlift)
  have himage : S.map f = U.map f :=
    le_antisymm (AddSubgroup.map_mono hSU) htop
  have heq := subgroup_eq_of_image_and_periodic f S U hSU himage hperiod
  refine ⟨heq, ?_⟩
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ U ⊓ f.ker := ⟨hSU hx.1, hperiodic hx.2⟩
    exact hmap (hdesc hx')
  · exact le_inf hlift hliftK

/-- Separates two-step induction from the mathematical obligations used by
the individual step. -/
theorem simultaneous_defect_induction (P Q : ℕ → Prop)
    (h0 : P 0) (h1 : P 1)
    (hstep : ∀ k, P k → P (k+2) ∧ Q (k+2)) :
    (∀ k, P k) ∧ (∀ k, Q (k+2)) := by
  have hall : ∀ k, P k :=
    two_step_defect_vanishing P h0 h1 (fun k hk => (hstep k hk).1)
  exact ⟨hall, fun k => (hstep k (hall k)).2⟩

#print axioms simultaneous_defect_step
#print axioms simultaneous_defect_induction

end BurnsideRankTwo
