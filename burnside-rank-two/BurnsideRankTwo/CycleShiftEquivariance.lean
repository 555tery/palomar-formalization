module

public import BurnsideRankTwo.GridShiftEquivariance
public import BurnsideRankTwo.GraphCycleNorms

@[expose] public section

namespace BurnsideRankTwo
namespace ChainCoordinates
open OMA.S_mo_485088 GridContraction ResidueTree

theorem coarseVertex_scale_shift (p l : ℕ) (hp : 0<p)
    [NeZero l] [NeZero (p*l)] (t : Grid l) (a : Grid (p*l)) :
    coarseVertex p l (scaleEmbed p l t*a) = t*coarseVertex p l a := by
  change Multiplicative.ofAdd
    (coarseCoord p l (((p*t.toAdd.1.val : ℕ) : ZMod (p*l))+a.toAdd.1),
     coarseCoord p l (((p*t.toAdd.2.val : ℕ) : ZMod (p*l))+a.toAdd.2)) =
      Multiplicative.ofAdd
    (t.toAdd.1+coarseCoord p l a.toAdd.1,t.toAdd.2+coarseCoord p l a.toAdd.2)
  rw [coarseCoord_shift p l hp,coarseCoord_shift p l hp,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

theorem edgeLabel_scale_shift (p l : ℕ) [NeZero l] [NeZero (p*l)]
    (t : Grid l) (a : Grid (p*l)) (i : Fin 2) :
    edgeLabel p l (scaleEmbed p l t*a) i = edgeLabel p l a i :=
  edgeLabel_block_shift p l t.toAdd.1.val t.toAdd.2.val a i

theorem gridContract_shift (p l : ℕ) (hp : 0<p)
    [NeZero l] [NeZero (p*l)] (t : Grid l) (z : Edges (Grid (p*l)) 2) :
    gridContract p l (coarseShift p l t z) =
      shiftEdges t (gridContract p l z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of z =>
    obtain ⟨a,i⟩ := z
    change contractEdges (gridProjection l) (coarseVertex p l) (edgeLabel p l)
      (shiftEdges (scaleEmbed p l t) (FreeAbelianGroup.of (a,i))) = _
    rw [shiftEdges,FreeAbelianGroup.lift_apply_of,contractEdges,FreeAbelianGroup.lift_apply_of,
      edgeLabel_scale_shift,coarseVertex_scale_shift p l hp]
    change (trace (gridProjection l) (edgeLabel p l a i)).cost (t*coarseVertex p l a) =
      shiftEdges t (contractEdges (gridProjection l) (coarseVertex p l) (edgeLabel p l)
        (FreeAbelianGroup.of (a,i)))
    rw [contractEdges,FreeAbelianGroup.lift_apply_of,shift_trace]
  | neg z hz => rw [map_neg,map_neg,map_neg,map_neg,hz]
  | add z w hz hw => rw [map_add,map_add,map_add,map_add,hz,hw]

theorem actualCycleEquiv_coarse (p l : ℕ) (hp : 1<p)
    [NeZero p] [NeZero l] [NeZero (p*l)]
    (z : (edgeBoundary (gridProjection (p*l))).ker) :
    (actualCycleEquiv p l hp z).1.val = gridContract p l z.val := by
  unfold actualCycleEquiv
  apply ContractionAssembly.cycleEquiv_fst

theorem actualCycleEquiv_extra (p l : ℕ) (hp : 1<p)
    [NeZero p] [NeZero l] [NeZero (p*l)]
    (z : (edgeBoundary (gridProjection (p*l))).ker) :
    (actualCycleEquiv p l hp z).2 = (edgeChainCoordinates p l (by omega) z.val).2.2 := by
  unfold actualCycleEquiv
  apply ContractionAssembly.cycleEquiv_snd

def fineCycleAction (p l : ℕ) [NeZero l] (t : Grid l) :
    (edgeBoundary (gridProjection (p*l))).ker →+
      (edgeBoundary (gridProjection (p*l))).ker :=
  shiftCycle (gridProjection (p*l)) (scaleEmbed p l t)

def lowerCycleProductAction (p l : ℕ) [NeZero p] (t : Grid l) :
    ((edgeBoundary (gridProjection l)).ker × FreeAbelianGroup (Grid l × ExtraEdge p)) →+
      ((edgeBoundary (gridProjection l)).ker × FreeAbelianGroup (Grid l × ExtraEdge p)) :=
  CoefficientNorm.prodAction (shiftCycle (gridProjection l)) cellShift t

/-- The actual integral cycle decomposition is R_l-equivariant. Therefore
it is valid on every induced coefficient ideal and not just after
rationalization. -/
theorem actualCycleEquiv_shift (p l : ℕ) (hp : 1<p)
    [NeZero p] [NeZero l] [NeZero (p*l)]
    (t : Grid l) (z : (edgeBoundary (gridProjection (p*l))).ker) :
    actualCycleEquiv p l hp (fineCycleAction p l t z) =
      lowerCycleProductAction p l t (actualCycleEquiv p l hp z) := by
  apply Prod.ext
  · apply Subtype.ext
    rw [actualCycleEquiv_coarse]
    change gridContract p l (coarseShift p l t z.val) =
      shiftEdges t (actualCycleEquiv p l hp z).1.val
    rw [actualCycleEquiv_coarse,gridContract_shift p l (by omega)]
  · rw [actualCycleEquiv_extra]
    change (edgeChainCoordinates p l (by omega) (coarseShift p l t z.val)).2.2 =
      cellShift t (actualCycleEquiv p l hp z).2
    rw [actualCycleEquiv_extra,edgeCoordinates_shift]

theorem inducedCycleNorms_split (p l : ℕ) (hp : 1<p)
    [NeZero p] [NeZero l] [NeZero (p*l)] :
    (CoefficientNorm.normLattice (fineCycleAction p l) l).map (actualCycleEquiv p l hp).toAddMonoidHom =
      (CoefficientNorm.normLattice (shiftCycle (gridProjection l)) l).prod
        (CoefficientNorm.normLattice (cellShift (Q := Grid l) (X := ExtraEdge p)) l) := by
  have he := CoefficientNorm.normLattice_map_eq (fineCycleAction p l)
    (lowerCycleProductAction p l) (actualCycleEquiv p l hp) (actualCycleEquiv_shift p l hp) l
  rw [he]
  change CoefficientNorm.normLattice (CoefficientNorm.prodAction
    (shiftCycle (gridProjection l)) (cellShift (Q := Grid l) (X := ExtraEdge p))) l = _
  exact CoefficientNorm.normLattice_prod _ _ _

end ChainCoordinates
end BurnsideRankTwo
