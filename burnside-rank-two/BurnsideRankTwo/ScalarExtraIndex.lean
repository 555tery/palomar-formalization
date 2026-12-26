module

public import BurnsideRankTwo.NormArrayProduct
public import BurnsideRankTwo.CoefficientArrayNorm

@[expose] public section

namespace BurnsideRankTwo
namespace ExtraBlocks

variable {A : Type} [AddCommGroup A]

def negArrayEquiv : (Multiplicative A → ℤ) ≃+ (A → ℤ) where
  toFun f a := f (Multiplicative.ofAdd (-a))
  invFun f a := f (-a.toAdd)
  left_inv f := by funext a; simp
  right_inv f := by funext a; simp
  map_add' _ _ := rfl

theorem negArrayEquiv_shift (t : Multiplicative A) (f : Multiplicative A → ℤ) :
    negArrayEquiv (arrayShift t f) = coefficientShift t (negArrayEquiv f) := by
  funext a
  change f (Multiplicative.ofAdd (-t.toAdd + -a)) =
    f (Multiplicative.ofAdd (-(a+t.toAdd)))
  congr 1
  abel

theorem scalarNormIndex [Finite A] (n : ℕ) (hexp : ∀ g : A, n • g = 0) :
    (CoefficientNorm.normLattice (arrayShift (Q := Multiplicative A)) n).index =
      (weightedNormLattice n (Set.range (fun g : A => AddSubgroup.zmultiples g))).index := by
  let I := CoefficientNorm.normLattice (arrayShift (Q := Multiplicative A)) n
  have he := CoefficientNorm.normLattice_map_eq (arrayShift (Q := Multiplicative A))
    coefficientShift negArrayEquiv negArrayEquiv_shift n
  change I.map negArrayEquiv.toAddMonoidHom = _ at he
  have hm := index_eq_of_equiv_map (negArrayEquiv (A := A)) I
    (CoefficientNorm.normLattice coefficientShift n) he
  exact hm.trans (congrArg AddSubgroup.index (coefficient_normLattice_eq_weighted n hexp))

end ExtraBlocks

namespace ChainCoordinates
open GridContraction ResidueTree
theorem extraNorm_index_weighted (p l : ℕ) [NeZero p] [NeZero l] :
    (CoefficientNorm.normLattice (ExtraBlocks.cellShift (Q := Grid l) (X := ExtraEdge p)) l).index =
      (weightedNormLattice l (Set.range (fun g : ZMod l × ZMod l => AddSubgroup.zmultiples g))).index ^ (p*p-1) := by
  rw [extraNorm_index_as_scalar,ExtraBlocks.scalarNormIndex]
  intro g
  apply Prod.ext <;> simp [nsmul_eq_mul]

end ChainCoordinates
end BurnsideRankTwo
