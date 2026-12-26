module

public import BurnsideRankTwo.AnalyticPresentation
public import Mathlib.Algebra.FreeAbelianGroup.Finsupp

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088

noncomputable def freeAbelianArrayEquiv (X : Type) [Finite X] :
    FreeAbelianGroup X ≃+ (X → ℤ) where
  toFun x := FreeAbelianGroup.toFinsupp x
  invFun f := Finsupp.toFreeAbelianGroup (Finsupp.equivFunOnFinite.symm f)
  left_inv x := by
    change Finsupp.toFreeAbelianGroup (Finsupp.equivFunOnFinite.symm
        (Finsupp.equivFunOnFinite (FreeAbelianGroup.toFinsupp x))) = x
    rw [Equiv.symm_apply_apply,Finsupp.toFreeAbelianGroup_toFinsupp]
  right_inv f := by
    change Finsupp.equivFunOnFinite (FreeAbelianGroup.toFinsupp
        (Finsupp.toFreeAbelianGroup (Finsupp.equivFunOnFinite.symm f))) = f
    rw [FreeAbelianGroup.toFinsupp_toFreeAbelianGroup,Equiv.apply_symm_apply]
  map_add' x y := by funext z; simp

def arrayReindexEquiv {X Y : Type} (e : X ≃ Y) : (X → ℤ) ≃+ (Y → ℤ) where
  toFun f y := f (e.symm y)
  invFun g x := g (e x)
  left_inv f := by funext x; simp
  right_inv f := by funext y; simp
  map_add' f g := rfl

def splitPairArrayEquiv (X : Type) : ((X × Fin 2) → ℤ) ≃+ ((X → ℤ) × (X → ℤ)) where
  toFun f := (fun x => f (x,0), fun x => f (x,1))
  invFun g z := if z.2=0 then g.1 z.1 else g.2 z.1
  left_inv f := by
    funext z
    obtain ⟨x,i⟩ := z
    fin_cases i <;> simp
  right_inv g := by
    apply Prod.ext <;> funext x <;> simp
  map_add' f g := rfl

noncomputable def binaryNegGrid (n : ℕ) [NeZero n] : Binary.A n ≃ (ZMod n × ZMod n) where
  toFun a := -Binary.xy a
  invFun v := (Binary.grid n).symm (-v)
  left_inv a := by
    change (Binary.grid n).symm (- -(Binary.grid n a)) = a
    simp
  right_inv v := by
    change -(Binary.grid n ((Binary.grid n).symm (-v)))=v
    simp

noncomputable def binaryVertexArray (n : ℕ) [NeZero n] :
    FreeAbelianGroup (Binary.A n) ≃+ ((ZMod n × ZMod n) → ℤ) := by
  letI : Finite (Binary.A n) := Finite.of_equiv _ (Binary.grid n).symm
  exact (freeAbelianArrayEquiv (Binary.A n)).trans (arrayReindexEquiv (binaryNegGrid n))

noncomputable def binaryEdgeArray (n : ℕ) [NeZero n] :
    Edges (Binary.A n) 2 ≃+ (((ZMod n × ZMod n) → ℤ) × ((ZMod n × ZMod n) → ℤ)) := by
  letI : Finite (Binary.A n) := Finite.of_equiv _ (Binary.grid n).symm
  exact ((freeAbelianArrayEquiv (Binary.A n × Fin 2)).trans
    (arrayReindexEquiv (Equiv.prodCongr (binaryNegGrid n) (Equiv.refl _)))).trans
      (splitPairArrayEquiv _)


noncomputable def intPointDelta {X : Type} (a v : X) : ℤ := by
  classical
  exact if v = a then 1 else 0

variable (n : ℕ) [NeZero n]

theorem binaryVertexArray_basis (a : Binary.A n) :
    binaryVertexArray n (FreeAbelianGroup.of a) =
      intPointDelta (binaryNegGrid n a) := by
  classical
  funext v
  change (FreeAbelianGroup.toFinsupp (FreeAbelianGroup.of a)) ((binaryNegGrid n).symm v) = _
  rw [FreeAbelianGroup.toFinsupp_of,Finsupp.single_apply,intPointDelta]
  have he : a = (binaryNegGrid n).symm v ↔ v = binaryNegGrid n a := by
    constructor
    · intro h
      rw [h,Equiv.apply_symm_apply]
    · intro h
      rw [h,Equiv.symm_apply_apply]
  simp [he]

theorem binaryEdgeArray_basis_x (a : Binary.A n) :
    binaryEdgeArray n (FreeAbelianGroup.of (a,(0 : Fin 2))) =
      (intPointDelta (binaryNegGrid n a),0) := by
  classical
  apply Prod.ext
  · funext v
    change (FreeAbelianGroup.toFinsupp (FreeAbelianGroup.of (a,(0 : Fin 2))))
        ((binaryNegGrid n).symm v,0) = intPointDelta (binaryNegGrid n a) v
    rw [FreeAbelianGroup.toFinsupp_of,Finsupp.single_apply,intPointDelta]
    have he : a = (binaryNegGrid n).symm v ↔ v = binaryNegGrid n a := by
      constructor
      · intro h; rw [h,Equiv.apply_symm_apply]
      · intro h; rw [h,Equiv.symm_apply_apply]
    simp [he]
  · funext v
    change (FreeAbelianGroup.toFinsupp (FreeAbelianGroup.of (a,(0 : Fin 2))))
        ((binaryNegGrid n).symm v,1) = 0
    rw [FreeAbelianGroup.toFinsupp_of,Finsupp.single_apply]
    simp

theorem binaryEdgeArray_basis_y (a : Binary.A n) :
    binaryEdgeArray n (FreeAbelianGroup.of (a,(1 : Fin 2))) =
      (0,intPointDelta (binaryNegGrid n a)) := by
  classical
  apply Prod.ext
  · funext v
    change (FreeAbelianGroup.toFinsupp (FreeAbelianGroup.of (a,(1 : Fin 2))))
        ((binaryNegGrid n).symm v,0) = 0
    rw [FreeAbelianGroup.toFinsupp_of,Finsupp.single_apply]
    simp
  · funext v
    change (FreeAbelianGroup.toFinsupp (FreeAbelianGroup.of (a,(1 : Fin 2))))
        ((binaryNegGrid n).symm v,1) = intPointDelta (binaryNegGrid n a) v
    rw [FreeAbelianGroup.toFinsupp_of,Finsupp.single_apply,intPointDelta]
    have he : a = (binaryNegGrid n).symm v ↔ v = binaryNegGrid n a := by
      constructor
      · intro h; rw [h,Equiv.apply_symm_apply]
      · intro h; rw [h,Equiv.symm_apply_apply]
    simp [he]


#print axioms binaryEdgeArray_basis_x
#print axioms binaryEdgeArray_basis_y

end BurnsideRankTwo
