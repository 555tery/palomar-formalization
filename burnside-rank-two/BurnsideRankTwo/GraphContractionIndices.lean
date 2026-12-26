module

public import BurnsideRankTwo.FullChainCoefficients
public import BurnsideRankTwo.GraphInducedRelations
public import BurnsideRankTwo.ScalarExtraIndex

@[expose] public section

namespace BurnsideRankTwo
namespace ChainCoordinates
open OMA.S_mo_485088 GridContraction ResidueTree

def fineInducedIntersection (p l : ℕ) [NeZero l] :
    AddSubgroup (edgeBoundary (gridProjection (p*l))).ker :=
  (CoefficientNorm.normLattice (coarseShift p l) l).comap
    (edgeBoundary (gridProjection (p*l))).ker.subtype

def coarseIntersection (l : ℕ) :
    AddSubgroup (edgeBoundary (gridProjection l)).ker :=
  (CoefficientNorm.normLattice (shiftEdges (D := Grid l) (d := 2)) l).comap
    (edgeBoundary (gridProjection l)).ker.subtype

/-- The second lattice equality in log55 §3(4). The actual fine cycle
intersection with the induced norm-edge lattice splits into the lower
cycle intersection and exactly the same extra factor as the relations. -/
theorem fineInducedIntersection_split (p l : ℕ) (hp : 1<p)
    [NeZero p] [NeZero l] [NeZero (p*l)] :
    (fineInducedIntersection p l).map (actualCycleEquiv p l hp).toAddMonoidHom =
      (coarseIntersection l).prod (extraNorm p l) := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (actualCycleEquiv_coeff_mem p l hp z).mp hz
  · intro hx
    let e := actualCycleEquiv p l hp
    refine ⟨e.symm x,?_,e.apply_symm_apply x⟩
    change (e.symm x).val ∈ CoefficientNorm.normLattice (coarseShift p l) l
    apply (actualCycleEquiv_coeff_mem p l hp (e.symm x)).mpr
    change (e (e.symm x)).1.val ∈ CoefficientNorm.normLattice shiftEdges l ∧
      (e (e.symm x)).2 ∈ CoefficientNorm.normLattice cellShift l
    rw [e.apply_symm_apply]
    exact hx

theorem fineInducedIntersection_index (p l : ℕ) (hp : 1<p)
    [NeZero p] [NeZero l] [NeZero (p*l)] :
    (fineInducedIntersection p l).index =
      (coarseIntersection l).index * (extraNorm p l).index := by
  calc
    _ = ((fineInducedIntersection p l).map (actualCycleEquiv p l hp).toAddMonoidHom).index :=
      (AddSubgroup.index_map_equiv _ _).symm
    _ = _ := by rw [fineInducedIntersection_split p l hp,AddSubgroup.index_prod]

/-- Index form of both equations of the original graph contraction
argument, with the original weighted scalar norm lattice factor. -/
theorem graphContraction_indices (p l : ℕ) (hp : 1<p)
    [NeZero p] [NeZero l] [NeZero (p*l)] :
    let a := (weightedNormLattice l (Set.range (fun g : ZMod l × ZMod l =>
      AddSubgroup.zmultiples g))).index
    (fineInducedRelations p l).index = (gridLowerRelations l).index * a^(p*p-1) ∧
    (fineInducedIntersection p l).index = (coarseIntersection l).index * a^(p*p-1) := by
  have he : (extraNorm p l).index =
      (weightedNormLattice l (Set.range (fun g : ZMod l × ZMod l =>
      AddSubgroup.zmultiples g))).index ^ (p*p-1) :=
    extraNorm_index_weighted p l
  exact ⟨by rw [fineInducedRelations_index p l hp,he],
    by rw [fineInducedIntersection_index p l hp,he]⟩

#print axioms graphContraction_indices
end ChainCoordinates
end BurnsideRankTwo
