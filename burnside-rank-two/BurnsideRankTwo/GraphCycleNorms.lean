module

public import BurnsideRankTwo.PowerRows
public import BurnsideRankTwo.CoefficientNorm

@[expose] public section

namespace BurnsideRankTwo
open OMA.S_mo_485088

variable {D : Type} [Group D] {d : ℕ}

def shiftVertices (t : D) : FreeAbelianGroup D →+ FreeAbelianGroup D :=
  FreeAbelianGroup.map (fun x => t*x)

theorem shift_edge_boundary (p : Words d →* D) (t : D) (x : Edges D d) :
    edgeBoundary p (shiftEdges t x) = shiftVertices t (edgeBoundary p x) := by
  induction x using FreeAbelianGroup.induction_on with
  | zero => simp
  | of z =>
    obtain ⟨a,i⟩ := z
    rw [shiftEdges,FreeAbelianGroup.lift_apply_of,edgeBoundary,
      FreeAbelianGroup.lift_apply_of,FreeAbelianGroup.lift_apply_of,map_sub,
      shiftVertices,FreeAbelianGroup.map_of_apply,FreeAbelianGroup.map_of_apply,mul_assoc]
  | neg x hx => simp only [map_neg,hx]
  | add x y hx hy => simp only [map_add,hx,hy]

def shiftCycle (p : Words d →* D) (t : D) :
    (edgeBoundary p).ker →+ (edgeBoundary p).ker where
  toFun x := ⟨shiftEdges t x.val,by
    change edgeBoundary p (shiftEdges t x.val)=0
    rw [shift_edge_boundary,show edgeBoundary p x.val=0 from x.property,map_zero]⟩
  map_zero' := by apply Subtype.ext; exact map_zero _
  map_add' x y := by apply Subtype.ext; exact map_add _ _ _

theorem subtype_cyclicNorm (p : Words d →* D) (n : ℕ) (t g : D)
    (x : (edgeBoundary p).ker) :
    (CoefficientNorm.cyclicNorm (shiftCycle p) n t g x).val =
      translatedNorm t g n x.val := by
  change (edgeBoundary p).ker.subtype (CoefficientNorm.cyclicNorm (shiftCycle p) n t g x) = _
  rw [CoefficientNorm.cyclicNorm_apply,map_sum,translatedNorm_sum_apply]
  exact Finset.sum_congr rfl fun j _ => rfl

/-- The abstract coefficient ideal on the actual cycle module is
literally the all-norm-cycle span used in the existing group presentation. -/
theorem normCycleLattice_as_edges (p : Words d →* D) (n : ℕ) :
    (CoefficientNorm.normLattice (shiftCycle p) n).map (edgeBoundary p).ker.subtype =
      AddSubgroup.closure (allNormCycles p n) := by
  apply le_antisymm
  · rw [AddSubgroup.map_le_iff_le_comap,CoefficientNorm.normLattice,AddSubgroup.closure_le]
    rintro _ ⟨t,g,x,rfl⟩
    change (CoefficientNorm.cyclicNorm (shiftCycle p) n t g x).val ∈
      AddSubgroup.closure (allNormCycles p n)
    rw [subtype_cyclicNorm]
    exact AddSubgroup.subset_closure ⟨t,g,x.val,x.property,rfl⟩
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨t,g,x,hx,rfl⟩
    let y : (edgeBoundary p).ker := ⟨x,hx⟩
    refine ⟨CoefficientNorm.cyclicNorm (shiftCycle p) n t g y,
      AddSubgroup.subset_closure ⟨t,g,y,rfl⟩,?_⟩
    exact subtype_cyclicNorm p n t g y

/-- All power relations lie in the cycle lattice when the graph's marked
group has exponent dividing n. -/
def powerCycleLattice (p : Words d →* D) (n : ℕ)
    (hexp : ∀ g : D, g^n=1) : AddSubgroup (edgeBoundary p).ker :=
  AddSubgroup.closure (Set.range fun z : D × Words d =>
    (⟨(trace p (z.2^n)).cost z.1,by
      change edgeBoundary p ((trace p (z.2^n)).cost z.1)=0
      exact power_boundary p n hexp z.1 z.2⟩ : (edgeBoundary p).ker))

theorem powerCycleLattice_as_edges (p : Words d →* D) (n : ℕ)
    (hexp : ∀ g : D, g^n=1) :
    (powerCycleLattice p n hexp).map (edgeBoundary p).ker.subtype =
      AddSubgroup.closure (Set.range fun z : D × Words d => (trace p (z.2^n)).cost z.1) := by
  apply le_antisymm
  · rw [AddSubgroup.map_le_iff_le_comap,powerCycleLattice,AddSubgroup.closure_le]
    rintro _ ⟨z,rfl⟩
    exact AddSubgroup.subset_closure ⟨z,rfl⟩
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨z,rfl⟩
    refine ⟨⟨(trace p (z.2^n)).cost z.1,power_boundary p n hexp z.1 z.2⟩,?_,rfl⟩
    exact AddSubgroup.subset_closure ⟨z,rfl⟩

end BurnsideRankTwo
