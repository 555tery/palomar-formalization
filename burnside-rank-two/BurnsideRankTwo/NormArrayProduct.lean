module

public import BurnsideRankTwo.CoefficientNorm
public import BurnsideRankTwo.EdgeArrayEquiv
public import BurnsideRankTwo.GridContraction
public import BurnsideRankTwo.ResidueEdges

@[expose] public section

namespace BurnsideRankTwo
namespace CoefficientNorm
open scoped BigOperators

variable {Q M I : Type*} [Group Q] [AddCommGroup M] [Fintype I]

def piAction (rho : Q → M →+ M) (t : Q) : (I → M) →+ (I → M) where
  toFun x i := rho t (x i)
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp

def evalBlock (i : I) : (I → M) →+ M where
  toFun x := x i
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable def singleBlock (i : I) : M →+ (I → M) := by
  classical
  exact {
    toFun x j := if j=i then x else 0
    map_zero' := by funext j; by_cases h : j=i <;> simp [h]
    map_add' x y := by funext j; by_cases h : j=i <;> simp [h] }

theorem normLattice_pi (rho : Q → M →+ M) (n : ℕ) :
    normLattice (piAction (I := I) rho) n =
      AddSubgroup.pi Set.univ (fun _ : I => normLattice rho n) := by
  classical
  apply le_antisymm
  · intro x hx i _
    exact normLattice_map_le (piAction rho) rho (evalBlock i)
      (fun _ _ => rfl) n ⟨x,hx,rfl⟩
  · intro x hx
    have hsingle (i : I) : singleBlock i (x i) ∈ normLattice (piAction rho) n := by
      apply normLattice_map_le rho (piAction rho) (singleBlock i) _ n
      · exact ⟨x i,hx i (Set.mem_univ _),rfl⟩
      · intro t y
        funext j
        by_cases h : j=i <;> simp [singleBlock,piAction,h]
    have he : x = ∑ i : I, singleBlock i (x i) := by
      funext j
      simp only [Finset.sum_apply,singleBlock,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
      simp
    rw [he]
    exact (normLattice (piAction rho) n).sum_mem fun i _ => hsingle i

theorem normLattice_pi_index (rho : Q → M →+ M) (n : ℕ) :
    (normLattice (piAction (I := I) rho) n).index =
      (normLattice rho n).index ^ Nat.card I := by
  rw [normLattice_pi,AddSubgroup.index_pi,Nat.card_eq_fintype_card]
  simp

end CoefficientNorm

namespace ExtraBlocks

variable {Q X : Type} [Group Q] [Finite Q] [Finite X]

def arrayShift (t : Q) : (Q → ℤ) →+ (Q → ℤ) where
  toFun f x := f (t⁻¹*x)
  map_zero' := rfl
  map_add' _ _ := rfl

def cellShift (t : Q) : FreeAbelianGroup (Q × X) →+ FreeAbelianGroup (Q × X) :=
  FreeAbelianGroup.map fun z => (t*z.1,z.2)

def curryArray : ((Q × X) → ℤ) ≃+ (X → Q → ℤ) where
  toFun f x q := f (q,x)
  invFun f z := f z.2 z.1
  left_inv f := by funext z; rcases z with ⟨q,x⟩; rfl
  right_inv f := rfl
  map_add' _ _ := rfl

noncomputable def blockArray : FreeAbelianGroup (Q × X) ≃+ (X → Q → ℤ) :=
  (freeAbelianArrayEquiv (Q × X)).trans curryArray

theorem freeArray_basis {A : Type} [Finite A] [DecidableEq A] (a b : A) :
    freeAbelianArrayEquiv A (FreeAbelianGroup.of a) b = (if a=b then (1:ℤ) else 0) := by
  classical
  change (FreeAbelianGroup.toFinsupp (FreeAbelianGroup.of a)) b = _
  rw [FreeAbelianGroup.toFinsupp_of,Finsupp.single_apply]

theorem blockArray_shift (t : Q) (z : FreeAbelianGroup (Q × X)) (i : X) (x : Q) :
    blockArray (cellShift t z) i x = blockArray z i (t⁻¹*x) := by
  classical
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of z =>
    obtain ⟨q,j⟩ := z
    rw [cellShift,FreeAbelianGroup.map_of_apply]
    change freeAbelianArrayEquiv (Q × X) (FreeAbelianGroup.of (t*q,j)) (x,i) =
      freeAbelianArrayEquiv (Q × X) (FreeAbelianGroup.of (q,j)) (t⁻¹*x,i)
    rw [freeArray_basis,freeArray_basis]
    have he : (t*q,j)=(x,i) ↔ (q,j)=(t⁻¹*x,i) := by
      rw [Prod.mk.injEq,Prod.mk.injEq]
      constructor
      · rintro ⟨h,hj⟩
        exact ⟨by rw [← h,inv_mul_cancel_left],hj⟩
      · rintro ⟨h,hj⟩
        exact ⟨by rw [h,mul_inv_cancel_left],hj⟩
    by_cases h : (t*q,j)=(x,i)
    · rw [if_pos h,if_pos (he.mp h)]
    · rw [if_neg h,if_neg (fun h' => h (he.mpr h'))]
  | neg z hz =>
    simp only [map_neg,Pi.neg_apply]
    rw [hz]
  | add z t hz ht =>
    simp only [map_add,Pi.add_apply]
    rw [hz,ht]

set_option maxHeartbeats 1000000 in
theorem blockArray_normIndex [Fintype X] (n : ℕ) :
    (CoefficientNorm.normLattice (cellShift (Q := Q) (X := X)) n).index =
      (CoefficientNorm.normLattice (arrayShift (Q := Q)) n).index ^ Nat.card X := by
  let I : AddSubgroup (FreeAbelianGroup (Q × X)) :=
    CoefficientNorm.normLattice (cellShift (Q := Q) (X := X)) n
  let J : AddSubgroup (X → Q → ℤ) :=
    CoefficientNorm.normLattice (CoefficientNorm.piAction (I := X) (arrayShift (Q := Q))) n
  let e : FreeAbelianGroup (Q × X) ≃+ (X → Q → ℤ) := blockArray
  have he (t : Q) (z : FreeAbelianGroup (Q × X)) :
      e (cellShift t z) = CoefficientNorm.piAction arrayShift t (e z) := by
    funext i x
    exact blockArray_shift t z i x
  have hm : I.map e.toAddMonoidHom = J :=
    CoefficientNorm.normLattice_map_eq (cellShift (Q := Q) (X := X))
      (CoefficientNorm.piAction (I := X) (arrayShift (Q := Q))) e he n
  have hi : (I.map e.toAddMonoidHom).index = I.index :=
    AddSubgroup.index_map_equiv I e
  have hj : J.index =
      (CoefficientNorm.normLattice (arrayShift (Q := Q)) n).index ^ Nat.card X :=
    CoefficientNorm.normLattice_pi_index (I := X) (arrayShift (Q := Q)) n
  change I.index = _
  rw [← hi,hm,hj]

end ExtraBlocks

namespace ChainCoordinates
open GridContraction ResidueTree

/-- The extra edge factor has the scalar norm-ideal index to the power
p²−1, precisely the index contribution in log 55 §5. -/
theorem extraNorm_index_as_scalar (p l : ℕ)
    [NeZero p] [NeZero l] :
    (CoefficientNorm.normLattice (ExtraBlocks.cellShift (Q := Grid l) (X := ExtraEdge p)) l).index =
      (CoefficientNorm.normLattice (ExtraBlocks.arrayShift (Q := Grid l)) l).index ^ (p*p-1) := by
  classical
  letI : Fintype (ExtraEdge p) := Fintype.ofFinite _
  rw [ExtraBlocks.blockArray_normIndex,card_extraEdge]

end ChainCoordinates
end BurnsideRankTwo
