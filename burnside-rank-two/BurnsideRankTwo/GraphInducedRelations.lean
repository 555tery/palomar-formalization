module

public import BurnsideRankTwo.CycleShiftEquivariance
public import BurnsideRankTwo.GraphRelationSplit
public import BurnsideRankTwo.EquivIndex

@[expose] public section

namespace BurnsideRankTwo
namespace ChainCoordinates
open OMA.S_mo_485088 GridContraction ResidueTree

theorem grid_exponent (n : ℕ) (g : Grid n) : g^n=1 := by
  change n • g.toAdd = ((0,0) : ZMod n × ZMod n)
  apply Prod.ext <;> simp [nsmul_eq_mul]

def gridPowerCycles (n : ℕ) : AddSubgroup (edgeBoundary (gridProjection n)).ker :=
  powerCycleLattice (gridProjection n) n (grid_exponent n)

def gridLowerRelations (n : ℕ) : AddSubgroup (edgeBoundary (gridProjection n)).ker :=
  gridPowerCycles n ⊔ CoefficientNorm.normLattice (shiftCycle (gridProjection n)) n

def fineInducedRelations (p l : ℕ) [NeZero l] :
    AddSubgroup (edgeBoundary (gridProjection (p*l))).ker :=
  gridPowerCycles (p*l) ⊔ CoefficientNorm.normLattice (fineCycleAction p l) l

theorem gridPowerCycles_as_edges (n : ℕ) :
    (gridPowerCycles n).map (edgeBoundary (gridProjection n)).ker.subtype = powerLattice n :=
  powerCycleLattice_as_edges (gridProjection n) n (grid_exponent n)

theorem gridNormCycles_as_edges (n : ℕ) :
    (CoefficientNorm.normLattice (shiftCycle (gridProjection n)) n).map
      (edgeBoundary (gridProjection n)).ker.subtype = normLattice n :=
  normCycleLattice_as_edges (gridProjection n) n

noncomputable def transportedPowers (p l : ℕ) (hp : 1<p)
    [NeZero p] [NeZero l] [NeZero (p*l)] :
    AddSubgroup ((edgeBoundary (gridProjection l)).ker × FreeAbelianGroup (Grid l × ExtraEdge p)) :=
  (gridPowerCycles (p*l)).map (actualCycleEquiv p l hp).toAddMonoidHom

def extraNorm (p l : ℕ) [NeZero p] :
    AddSubgroup (FreeAbelianGroup (Grid l × ExtraEdge p)) :=
  CoefficientNorm.normLattice (cellShift (Q := Grid l) (X := ExtraEdge p)) l

/-- The extra coordinates of fine power rows are in the lower coefficient
norm ideal by equivariance of the integral basis change. -/
theorem transportedPowers_extra (p l : ℕ) (hp : 1<p)
    [NeZero p] [NeZero l] [NeZero (p*l)]
    (z : (edgeBoundary (gridProjection l)).ker × FreeAbelianGroup (Grid l × ExtraEdge p))
    (hz : z ∈ transportedPowers p l hp) : z.2 ∈ extraNorm p l := by
  obtain ⟨x,hx,rfl⟩ := hz
  have he : x.val ∈ powerLattice (p*l) := by
    rw [← gridPowerCycles_as_edges]
    exact ⟨x,hx,rfl⟩
  have hn := powerLattice_le_inducedNormEdges p l he
  let f : Edges (Grid (p*l)) 2 →+ FreeAbelianGroup (Grid l × ExtraEdge p) :=
    (AddMonoidHom.snd _ _).comp ((AddMonoidHom.snd _ _).comp
      (edgeChainCoordinates p l (by omega)).toAddMonoidHom)
  have hf : ∀ t y, f (coarseShift p l t y) = cellShift t (f y) := by
    intro t y
    change (edgeChainCoordinates p l (by omega) (coarseShift p l t y)).2.2 =
      cellShift t (edgeChainCoordinates p l (by omega) y).2.2
    rw [edgeCoordinates_shift]
  have hm := CoefficientNorm.normLattice_map_le (coarseShift p l) cellShift f hf l
    ⟨x.val,hn,rfl⟩
  change (actualCycleEquiv p l hp x).2 ∈ extraNorm p l
  rw [actualCycleEquiv_extra]
  exact hm

theorem transportedPowers_coarse_as_edges (p l : ℕ) (hp : 1<p)
    [NeZero p] [NeZero l] [NeZero (p*l)] :
    ((transportedPowers p l hp).map (AddMonoidHom.fst _ _)).map
      (edgeBoundary (gridProjection l)).ker.subtype =
      (powerLattice (p*l)).map (gridContract p l) := by
  ext y
  constructor
  · rintro ⟨z,⟨u,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
    refine ⟨x.val,?_,?_⟩
    · rw [← gridPowerCycles_as_edges]
      exact ⟨x,hx,rfl⟩
    · exact (actualCycleEquiv_coarse p l hp x).symm
  · rintro ⟨x,hx,rfl⟩
    rw [← gridPowerCycles_as_edges] at hx
    obtain ⟨z,hz,rfl⟩ := hx
    refine ⟨(actualCycleEquiv p l hp z).1,?_,actualCycleEquiv_coarse p l hp z⟩
    exact ⟨actualCycleEquiv p l hp z,⟨z,hz,rfl⟩,rfl⟩

/-- The coarse projection of the fine power span, together with the
lower norm-cycle span, is exactly the lower relation lattice. -/
theorem transportedPowers_coarse (p l : ℕ) (hp : 1<p)
    [NeZero p] [NeZero l] [NeZero (p*l)] :
    (transportedPowers p l hp).map (AddMonoidHom.fst _ _) ⊔
      CoefficientNorm.normLattice (shiftCycle (gridProjection l)) l = gridLowerRelations l := by
  let P := (transportedPowers p l hp).map (AddMonoidHom.fst _ _) ⊔
      CoefficientNorm.normLattice (shiftCycle (gridProjection l)) l
  let Q := gridLowerRelations l
  let sub := (edgeBoundary (gridProjection l)).ker.subtype
  have he : P.map sub = Q.map sub := by
    unfold P Q sub gridLowerRelations
    rw [AddSubgroup.map_sup,AddSubgroup.map_sup,
      transportedPowers_coarse_as_edges,gridNormCycles_as_edges,
      gridPowerCycles_as_edges,contracted_power_sup_norm p l hp]
  change P = Q
  apply le_antisymm
  · intro x hx
    have h : x.val ∈ P.map sub := ⟨x,hx,rfl⟩
    rw [he] at h
    obtain ⟨y,hy,hyx⟩ := h
    exact (Subtype.ext hyx) ▸ hy
  · intro x hx
    have h : x.val ∈ Q.map sub := ⟨x,hx,rfl⟩
    rw [← he] at h
    obtain ⟨y,hy,hyx⟩ := h
    exact (Subtype.ext hyx) ▸ hy

/-- Log 55 §3 equation (4), first identity: in the integral cycle
coordinates, the fine induced relation lattice is exactly the product
of the lower relation lattice and the extra coefficient norm ideal.
The p²−1 count of extra factors is provided by card_extraEdge. -/
theorem fineInducedRelations_split (p l : ℕ) (hp : 1<p)
    [NeZero p] [NeZero l] [NeZero (p*l)] :
    (fineInducedRelations p l).map (actualCycleEquiv p l hp).toAddMonoidHom =
      (gridLowerRelations l).prod (extraNorm p l) := by
  rw [fineInducedRelations,AddSubgroup.map_sup,inducedCycleNorms_split p l hp]
  exact graph_relation_split (transportedPowers p l hp)
    (CoefficientNorm.normLattice (shiftCycle (gridProjection l)) l)
    (gridLowerRelations l) (extraNorm p l)
    (transportedPowers_extra p l hp) (transportedPowers_coarse p l hp)

theorem fineInducedRelations_index (p l : ℕ) (hp : 1<p)
    [NeZero p] [NeZero l] [NeZero (p*l)] :
    (fineInducedRelations p l).index =
      (gridLowerRelations l).index * (extraNorm p l).index := by
  have hi := index_eq_of_equiv_map (actualCycleEquiv p l hp) (fineInducedRelations p l)
    ((gridLowerRelations l).prod (extraNorm p l)) (fineInducedRelations_split p l hp)
  exact hi.trans (AddSubgroup.index_prod _ _)

#print axioms fineInducedRelations_split
end ChainCoordinates
end BurnsideRankTwo
