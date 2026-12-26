module

public import BurnsideRankTwo.DefectInduction
public import BurnsideRankTwo.SignedGraphNormCoverage

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

/-- Cycles with both signed edge coefficient arrays in the full norm lattice. -/
noncomputable def signedFullNormCycles (p k : ℕ) [Fact p.Prime] :
    AddSubgroup (Edges (Binary.A (p^(k+1))) 2) where
  carrier := {e | e ∈ analyticCycleLattice (p^(k+1)) ∧
    (binaryEdgeArray (p^(k+1)) e).1 ∈
      weightedNormLattice (p^(k+1)) (cyclicNormFamily (NormPlane p (k+1))) ∧
    (binaryEdgeArray (p^(k+1)) e).2 ∈
      weightedNormLattice (p^(k+1)) (cyclicNormFamily (NormPlane p (k+1)))}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    refine ⟨(analyticCycleLattice _).add_mem ha.1 hb.1, ?_, ?_⟩
    · simpa only [map_add, Prod.fst_add] using
        (weightedNormLattice (p^(k+1)) (cyclicNormFamily (NormPlane p (k+1)))).add_mem ha.2.1 hb.2.1
    · simpa only [map_add, Prod.snd_add] using
        (weightedNormLattice (p^(k+1)) (cyclicNormFamily (NormPlane p (k+1)))).add_mem ha.2.2 hb.2.2
  neg_mem' := by
    intro a ha
    refine ⟨(analyticCycleLattice _).neg_mem ha.1, ?_, ?_⟩
    · simpa only [map_neg, Prod.fst_neg] using
        (weightedNormLattice (p^(k+1)) (cyclicNormFamily (NormPlane p (k+1)))).neg_mem ha.2.1
    · simpa only [map_neg, Prod.snd_neg] using
        (weightedNormLattice (p^(k+1)) (cyclicNormFamily (NormPlane p (k+1)))).neg_mem ha.2.2

/-- Primitive projection coverage is the actual signed graph saturation,
not a separate hypothesis. -/
theorem signed_full_norm_cycles_projection_le (p k : ℕ) [Fact p.Prime] :
    (signedFullNormCycles p k).map (signedChartQProjection p k) ≤
      (analyticRelationLattice (p^(k+1))).map (signedChartQProjection p k) := by
  intro a ha
  obtain ⟨e,he,rfl⟩ := ha
  have hζ := Complex.isPrimitiveRoot_exp (p^(k+1))
    (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact signed_graph_cycle_projection_of_full_norm p k hζ e he.1 he.2.1 he.2.2

/-- Log55's simultaneous step on the actual signed graph projection.
The remaining hypotheses are the inclusion S≤U, periodic cycle descent,
the lower contraction implication, and the pullback-relation inclusion. -/
theorem signed_defect_step (p k : ℕ) [Fact p.Prime]
    {L : Type*} [AddCommGroup L] (tau : L →+ Edges (Binary.A (p^(k+1))) 2)
    (K : AddSubgroup (Edges (Binary.A (p^(k+1))) 2)) (D F : AddSubgroup L)
    (hSU : analyticRelationLattice (p^(k+1)) ≤ signedFullNormCycles p k)
    (hdesc : signedFullNormCycles p k ⊓ (signedChartQProjection p k).ker ≤ D.map tau)
    (hcontract : D ≤ F)
    (hlift : F.map tau ≤ analyticRelationLattice (p^(k+1)))
    (hperiodic : K ≤ (signedChartQProjection p k).ker)
    (hliftK : F.map tau ≤ K) :
    analyticRelationLattice (p^(k+1)) = signedFullNormCycles p k ∧
      analyticRelationLattice (p^(k+1)) ⊓ K = F.map tau := by
  exact simultaneous_defect_step (signedChartQProjection p k) tau
    (analyticRelationLattice (p^(k+1))) (signedFullNormCycles p k) K D F
    hSU (signed_full_norm_cycles_projection_le p k) hdesc hcontract hlift hperiodic hliftK

#print axioms signed_full_norm_cycles_projection_le
#print axioms signed_defect_step

end BurnsideRankTwo
