module

public import BurnsideRankTwo.EdgeArrayEquiv

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators
open OMA.S_mo_485088

variable (p : ℕ) [NeZero p]

def gridIntTotal : ((ZMod p × ZMod p) → ℤ) →+ ℤ where
  toFun f := ∑ v, f v
  map_zero' := by simp
  map_add' f g := by simp [Finset.sum_add_distrib]


theorem gridIntTotal_pointDelta (a : ZMod p × ZMod p) :
    gridIntTotal p (intPointDelta a) = 1 := by
  classical
  change (∑ v : ZMod p × ZMod p, intPointDelta a v)=1
  rw [Finset.sum_eq_single a]
  · simp [intPointDelta]
  · intro b _ hb; simp [intPointDelta,hb]
  · simp


def gridIntShiftDiff (a : ZMod p × ZMod p) :
    ((ZMod p × ZMod p) → ℤ) →+ ((ZMod p × ZMod p) → ℤ) where
  toFun f v := f (v+a)-f v
  map_zero' := by funext v; simp
  map_add' f g := by funext v; simp [Pi.add_apply]; abel

def gridIntBoundary :
    (((ZMod p × ZMod p) → ℤ) × ((ZMod p × ZMod p) → ℤ)) →+
      ((ZMod p × ZMod p) → ℤ) where
  toFun x := gridIntShiftDiff p (1,0) x.1 + gridIntShiftDiff p (0,1) x.2
  map_zero' := by simp
  map_add' x y := by change _ = _; simp only [Prod.fst_add,Prod.snd_add,map_add]; abel

theorem gridIntTotal_shiftDiff (a : ZMod p × ZMod p) (f : (ZMod p × ZMod p) → ℤ) :
    gridIntTotal p (gridIntShiftDiff p a f) = 0 := by
  change (∑ v : ZMod p × ZMod p, (f (v+a) - f v)) = 0
  rw [Finset.sum_sub_distrib,sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

theorem gridIntBoundary_total (f : ((ZMod p × ZMod p) → ℤ) × ((ZMod p × ZMod p) → ℤ)) :
    gridIntTotal p (gridIntBoundary p f)=0 := by
  change gridIntTotal p (gridIntShiftDiff p (1,0) f.1 + gridIntShiftDiff p (0,1) f.2)=0
  rw [map_add,gridIntTotal_shiftDiff,gridIntTotal_shiftDiff,add_zero]

theorem gridDelta_shiftDiff (a t : ZMod p × ZMod p) :
    gridIntShiftDiff p t (intPointDelta a) =
      intPointDelta (a-t)-intPointDelta a := by
  funext v
  have he : v+t=a ↔ v=a-t := eq_sub_iff_add_eq.symm
  simp [gridIntShiftDiff,intPointDelta,he]

theorem gridDelta_x_mem_range (i : ℕ) (y : ZMod p) :
    intPointDelta ((i : ZMod p),y)-intPointDelta (0,y) ∈ (gridIntBoundary p).range := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hgen : -(gridIntShiftDiff p (1,0) (intPointDelta (((i+1 : ℕ) : ZMod p),y))) ∈
        (gridIntBoundary p).range := by
      apply (gridIntBoundary p).range.neg_mem
      refine ⟨(intPointDelta (((i+1 : ℕ) : ZMod p),y),0),?_⟩
      change gridIntShiftDiff p (1,0) _ + gridIntShiftDiff p (0,1) 0= _
      simp
    rw [gridDelta_shiftDiff] at hgen
    have he : ((((i+1 : ℕ) : ZMod p),y)-(1,0)) = ((i : ZMod p),y) := by
      ext <;> simp
    rw [he] at hgen
    have hh := (gridIntBoundary p).range.add_mem hgen ih
    convert hh using 1 <;> abel

theorem gridDelta_y_mem_range (i : ℕ) :
    intPointDelta (0,(i : ZMod p))-intPointDelta (0,0) ∈ (gridIntBoundary p).range := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hgen : -(gridIntShiftDiff p (0,1) (intPointDelta (0,((i+1 : ℕ) : ZMod p)))) ∈
        (gridIntBoundary p).range := by
      apply (gridIntBoundary p).range.neg_mem
      refine ⟨(0,intPointDelta (0,((i+1 : ℕ) : ZMod p))),?_⟩
      change gridIntShiftDiff p (1,0) 0 + gridIntShiftDiff p (0,1) _= _
      simp
    rw [gridDelta_shiftDiff] at hgen
    have he : (((0 : ZMod p),((i+1 : ℕ) : ZMod p))-(0,1)) = (0,(i : ZMod p)) := by
      ext <;> simp
    rw [he] at hgen
    have hh := (gridIntBoundary p).range.add_mem hgen ih
    convert hh using 1 <;> abel

theorem gridDelta_mem_range (a : ZMod p × ZMod p) :
    intPointDelta a-intPointDelta 0 ∈ (gridIntBoundary p).range := by
  have h1 := gridDelta_x_mem_range p a.1.val a.2
  have h2 := gridDelta_y_mem_range p a.2.val
  rw [ZMod.natCast_zmod_val] at h1 h2
  have hh := (gridIntBoundary p).range.add_mem h1 h2
  convert hh using 1
  change _ = intPointDelta (a.1,a.2)-intPointDelta (0,a.2) +
    (intPointDelta (0,a.2)-intPointDelta 0)
  rw [Prod.mk.eta]
  abel

theorem gridIntBoundary_range : (gridIntBoundary p).range = (gridIntTotal p).ker := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact gridIntBoundary_total p x
  · intro f hf
    classical
    have he : f = ∑ a : ZMod p × ZMod p, f a • (intPointDelta a-intPointDelta 0) := by
      funext v
      simp only [Finset.sum_apply,zsmul_eq_mul,Pi.mul_apply,Pi.intCast_apply,Int.cast_id,Pi.sub_apply,mul_sub]
      rw [Finset.sum_sub_distrib,← Finset.sum_mul]
      have hz : ∑ a : ZMod p × ZMod p, f a = 0 := hf
      rw [hz,zero_mul,sub_zero,Finset.sum_eq_single v]
      · simp [intPointDelta]
      · intro a _ ha; simp [intPointDelta,Ne.symm ha]
      · simp
    rw [he]
    exact AddSubgroup.sum_mem _ (fun a _ => (gridIntBoundary p).range.zsmul_mem (gridDelta_mem_range p a) (f a))

theorem negGrid_mul_x (a : Binary.A p) :
    binaryNegGrid p (a*Binary.X p) = binaryNegGrid p a-(1,0) := by
  change -Binary.xy (a*Binary.X p) = -(Binary.xy a)-(1,0)
  rw [Binary.xy_mul,Binary.xy_X]
  abel

theorem negGrid_mul_y (a : Binary.A p) :
    binaryNegGrid p (a*Binary.Y p) = binaryNegGrid p a-(0,1) := by
  change -Binary.xy (a*Binary.Y p) = -(Binary.xy a)-(0,1)
  rw [Binary.xy_mul,Binary.xy_Y]
  abel

theorem grid_edgeBoundary_transport (e : Edges (Binary.A p) 2) :
    binaryVertexArray p (edgeBoundary (Binary.P p) e) =
      gridIntBoundary p (binaryEdgeArray p e) := by
  induction e using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg z hz => rw [map_neg,map_neg,map_neg,map_neg,hz]
  | add z w hz hw => rw [map_add,map_add,map_add,map_add,hz,hw]
  | of z =>
    obtain ⟨a,i⟩ := z
    fin_cases i
    · change binaryVertexArray p (edgeBoundary (Binary.P p) (FreeAbelianGroup.of (a,(0 : Fin 2)))) = gridIntBoundary p (binaryEdgeArray p (FreeAbelianGroup.of (a,(0 : Fin 2))))
      rw [binaryEdgeArray_basis_x]
      change binaryVertexArray p (edgeBoundary (Binary.P p) (FreeAbelianGroup.of (a,(0 : Fin 2)))) =
        gridIntShiftDiff p (1,0) (intPointDelta (binaryNegGrid p a)) + gridIntShiftDiff p (0,1) 0
      rw [map_zero,add_zero,gridDelta_shiftDiff,edgeBoundary,FreeAbelianGroup.lift_apply_of,
        map_sub,binaryVertexArray_basis,binaryVertexArray_basis]
      exact congrArg (fun x => intPointDelta x-intPointDelta (binaryNegGrid p a)) (negGrid_mul_x p a)
    · change binaryVertexArray p (edgeBoundary (Binary.P p) (FreeAbelianGroup.of (a,(1 : Fin 2)))) = gridIntBoundary p (binaryEdgeArray p (FreeAbelianGroup.of (a,(1 : Fin 2))))
      rw [binaryEdgeArray_basis_y]
      change binaryVertexArray p (edgeBoundary (Binary.P p) (FreeAbelianGroup.of (a,(1 : Fin 2)))) =
        gridIntShiftDiff p (1,0) 0 + gridIntShiftDiff p (0,1) (intPointDelta (binaryNegGrid p a))
      rw [map_zero,zero_add,gridDelta_shiftDiff,edgeBoundary,FreeAbelianGroup.lift_apply_of,
        map_sub,binaryVertexArray_basis,binaryVertexArray_basis]
      exact congrArg (fun x => intPointDelta x-intPointDelta (binaryNegGrid p a)) (negGrid_mul_y p a)

theorem grid_cycleLattice_transport :
    (analyticCycleLattice p).map (binaryEdgeArray p).toAddMonoidHom = (gridIntBoundary p).ker := by
  ext f
  constructor
  · rintro ⟨e,he,rfl⟩
    change gridIntBoundary p (binaryEdgeArray p e)=0
    rw [← grid_edgeBoundary_transport,show edgeBoundary (Binary.P p) e=0 from he,map_zero]
  · intro hf
    obtain ⟨e,rfl⟩ := (binaryEdgeArray p).surjective f
    refine ⟨e,?_,rfl⟩
    change edgeBoundary (Binary.P p) e=0
    apply (binaryVertexArray p).injective
    rw [map_zero,grid_edgeBoundary_transport]
    exact hf


#print axioms gridIntBoundary_range
#print axioms grid_edgeBoundary_transport
#print axioms grid_cycleLattice_transport

end BurnsideRankTwo
