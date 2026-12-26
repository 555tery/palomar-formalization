module

public import BurnsideRankTwo.GridCycleLift
public import BurnsideRankTwo.CoefficientNorm

@[expose] public section

namespace BurnsideRankTwo
namespace GridContraction
open OMA.S_mo_485088

def scaleCoord (p l : ℕ) (x : ZMod l) : ZMod (p*l) :=
  ((p*x.val : ℕ) : ZMod (p*l))

theorem scaleCoord_natCast (p l a : ℕ) :
    scaleCoord p l (a : ZMod l) = (p*a : ℕ) := by
  rw [scaleCoord,ZMod.val_natCast,scaled_value]

theorem scaleCoord_add (p l : ℕ) [NeZero l] (x y : ZMod l) :
    scaleCoord p l (x+y) = scaleCoord p l x+scaleCoord p l y := by
  obtain ⟨a,rfl⟩ := ZMod.natCast_zmod_surjective x
  obtain ⟨b,rfl⟩ := ZMod.natCast_zmod_surjective y
  rw [← Nat.cast_add,scaleCoord_natCast,scaleCoord_natCast,scaleCoord_natCast,
    Nat.mul_add,Nat.cast_add]

/-- Coarse translations act by translation by multiples of p on the fine
torus. This is a genuine group homomorphism, unlike the coordinate floor. -/
def scaleEmbed (p l : ℕ) [NeZero l] : Grid l →* Grid (p*l) where
  toFun x := Multiplicative.ofAdd (scaleCoord p l x.toAdd.1,scaleCoord p l x.toAdd.2)
  map_one' := by
    change Multiplicative.ofAdd (scaleCoord p l 0,scaleCoord p l 0) = Multiplicative.ofAdd (0,0)
    simp [scaleCoord]
  map_mul' x y := by
    change Multiplicative.ofAdd
      (scaleCoord p l (x.toAdd.1+y.toAdd.1),scaleCoord p l (x.toAdd.2+y.toAdd.2)) =
      Multiplicative.ofAdd
      (scaleCoord p l x.toAdd.1+scaleCoord p l y.toAdd.1,
        scaleCoord p l x.toAdd.2+scaleCoord p l y.toAdd.2)
    rw [scaleCoord_add,scaleCoord_add]

theorem scale_reduce (p l : ℕ) [NeZero (p*l)] (x : ZMod (p*l)) :
    scaleCoord p l (reduceCoord p l x) = (p*x.val : ℕ) := by
  calc
    _ = scaleCoord p l (reduceCoord p l (x.val : ZMod (p*l))) := by
      rw [ZMod.natCast_zmod_val]
    _ = _ := by rw [map_natCast,scaleCoord_natCast]

theorem scaleEmbed_projection (p l : ℕ) [NeZero l] [NeZero (p*l)] (w : Words 2) :
    scaleEmbed p l (gridProjection l w) = (gridProjection (p*l) w)^p := by
  rw [← reduceGrid_projection p l w,power_displacement_block]
  change Multiplicative.ofAdd
    (scaleCoord p l (reduceCoord p l (gridProjection (p*l) w).toAdd.1),
      scaleCoord p l (reduceCoord p l (gridProjection (p*l) w).toAdd.2)) = _
  rw [scale_reduce,scale_reduce]

def coarseShift (p l : ℕ) [NeZero l] (t : Grid l) : Edges (Grid (p*l)) 2 →+ Edges (Grid (p*l)) 2 :=
  shiftEdges (scaleEmbed p l t)

theorem shiftEdges_mul_apply {D : Type} [Group D] {d : ℕ}
    (a b : D) (x : Edges D d) :
    shiftEdges (a*b) x = shiftEdges a (shiftEdges b x) := by
  induction x using FreeAbelianGroup.induction_on with
  | zero => simp
  | of z =>
    obtain ⟨t,i⟩ := z
    simp [shiftEdges,FreeAbelianGroup.lift_apply_of,mul_assoc]
  | neg x hx => simp only [map_neg,hx]
  | add x y hx hy => simp only [map_add,hx,hy]

/-- Every fine m-power chain belongs to the lower coefficient norm ideal
acting on fine edges through coarse translations (m=p·l).
This controls all extra edge coordinates of power rows after an equivariant
unimodular change of basis, not merely the coarse projection. -/
theorem powerLattice_le_inducedNormEdges (p l : ℕ)
    [NeZero l] [NeZero (p*l)] :
    powerLattice (p*l) ≤ CoefficientNorm.normLattice (coarseShift p l) l := by
  rw [powerLattice,AddSubgroup.closure_le]
  rintro _ ⟨⟨a,w⟩,rfl⟩
  change (trace (gridProjection (p*l)) (w^(p*l))).cost a ∈
    CoefficientNorm.normLattice (coarseShift p l) l
  rw [pow_mul,power_trace_as_norm]
  apply AddSubgroup.subset_closure
  refine ⟨1,gridProjection l w,shiftEdges a ((trace (gridProjection (p*l)) (w^p)).cost 1),?_⟩
  rw [translatedNorm_sum_apply,CoefficientNorm.cyclicNorm_apply]
  apply Finset.sum_congr rfl
  intro j _
  unfold coarseShift
  rw [one_mul, show scaleEmbed p l ((gridProjection l w)^j) = ((gridProjection (p*l) w)^p)^j by
    rw [map_pow,scaleEmbed_projection], ← shiftEdges_mul_apply]
  simp only [map_pow,mul_comm]

end GridContraction
end BurnsideRankTwo
