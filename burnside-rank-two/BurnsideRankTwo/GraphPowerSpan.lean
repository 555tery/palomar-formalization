module

public import BurnsideRankTwo.GridPowerTransfer
public import BurnsideRankTwo.PowerRows

@[expose] public section

namespace BurnsideRankTwo
namespace GridContraction
open OMA.S_mo_485088

theorem coarseVertex_surjective (p l : ℕ) (hp : 0<p) [NeZero l] :
    Function.Surjective (coarseVertex p l) := by
  intro b
  refine ⟨Multiplicative.ofAdd (((p*b.toAdd.1.val : ℕ) : ZMod (p*l)),
    ((p*b.toAdd.2.val : ℕ) : ZMod (p*l))), ?_⟩
  change Multiplicative.ofAdd
    (coarseCoord p l ((p*b.toAdd.1.val : ℕ) : ZMod (p*l)),
      coarseCoord p l ((p*b.toAdd.2.val : ℕ) : ZMod (p*l))) = b
  rw [coarseCoord_natCast p l _ hp,coarseCoord_natCast p l _ hp,
    Nat.mul_div_cancel_left _ hp,Nat.mul_div_cancel_left _ hp,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  rfl

def powerLattice (n : ℕ) : AddSubgroup (Edges (Grid n) 2) :=
  AddSubgroup.closure (Set.range fun z : Grid n × Words 2 =>
    (trace (gridProjection n) (z.2^n)).cost z.1)

def normLattice (n : ℕ) : AddSubgroup (Edges (Grid n) 2) :=
  AddSubgroup.closure (allNormCycles (gridProjection n) n)

def gridContract (p l : ℕ) : Edges (Grid (p*l)) 2 →+ Edges (Grid l) 2 :=
  contractEdges (gridProjection l) (coarseVertex p l) (edgeLabel p l)

theorem powerLattice_map_le (p l : ℕ) (hp : 1<p) [NeZero (p*l)] :
    (powerLattice (p*l)).map (gridContract p l) ≤ powerLattice l := by
  rw [AddSubgroup.map_le_iff_le_comap,powerLattice, AddSubgroup.closure_le]
  rintro _ ⟨⟨a,w⟩,rfl⟩
  change gridContract p l ((trace (gridProjection (p*l)) (w^(p*l))).cost a) ∈ powerLattice l
  rw [gridContract,grid_contract_power p l hp]
  exact AddSubgroup.subset_closure ⟨(coarseVertex p l a,
    contractWord (gridProjection (p*l)) (edgeLabel p l) a (w^p)),rfl⟩

/-- All lower power rows are obtained by contraction modulo the lower
norm-cycle lattice. The contracted path has the specified displacement;
no unverified assertion that it is the identical original word is used. -/
theorem powerLattice_le_contracted_sup_norm (p l : ℕ) (hp : 1<p)
    [NeZero (p*l)] [NeZero l] :
    powerLattice l ≤ (powerLattice (p*l)).map (gridContract p l) ⊔ normLattice l := by
  rw [powerLattice,AddSubgroup.closure_le]
  rintro _ ⟨⟨b,w⟩,rfl⟩
  obtain ⟨a,ha⟩ := coarseVertex_surjective p l (by omega) b
  let u := contractWord (gridProjection (p*l)) (edgeLabel p l) a (w^p)
  let c := (trace (gridProjection l) (w^l)).cost b -
    (trace (gridProjection l) (u^l)).cost b
  have he : gridProjection l w = gridProjection l u :=
    (contract_block_displacement p l hp a w).symm
  have hc : c ∈ normLattice l := by
    unfold c normLattice
    rw [power_trace_difference _ _ _ he]
    apply AddSubgroup.subset_closure
    exact ⟨b,gridProjection l w,
      (trace (gridProjection l) w).cost 1 - (trace (gridProjection l) u).cost 1,
      trace_difference_cycle _ _ _ he,rfl⟩
  have hx : (trace (gridProjection l) (u^l)).cost b ∈
      (powerLattice (p*l)).map (gridContract p l) := by
    refine ⟨(trace (gridProjection (p*l)) (w^(p*l))).cost a,
      AddSubgroup.subset_closure ⟨(a,w),rfl⟩,?_⟩
    rw [gridContract,grid_contract_power p l hp,ha]
  exact AddSubgroup.mem_sup.mpr ⟨_,hx,c,hc,by unfold c; abel⟩

theorem contracted_power_sup_norm (p l : ℕ) (hp : 1<p)
    [NeZero (p*l)] [NeZero l] :
    (powerLattice (p*l)).map (gridContract p l) ⊔ normLattice l =
      powerLattice l ⊔ normLattice l := by
  apply le_antisymm
  · exact sup_le ((powerLattice_map_le p l hp).trans le_sup_left) le_sup_right
  · exact sup_le (powerLattice_le_contracted_sup_norm p l hp) le_sup_right

#print axioms contracted_power_sup_norm
end GridContraction
end BurnsideRankTwo
