module

public import BurnsideRankTwo.GridContraction

@[expose] public section

namespace BurnsideRankTwo
namespace GridContraction
open OMA.S_mo_485088

theorem power_displacement_block (p l : ℕ) [NeZero (p*l)] (w : Words 2) :
    (gridProjection (p*l) w)^p = Multiplicative.ofAdd
      (((p*(gridProjection (p*l) w).toAdd.1.val : ℕ) : ZMod (p*l)),
       ((p*(gridProjection (p*l) w).toAdd.2.val : ℕ) : ZMod (p*l))) := by
  change p • (gridProjection (p*l) w).toAdd =
    (((p*(gridProjection (p*l) w).toAdd.1.val : ℕ) : ZMod (p*l)),
       ((p*(gridProjection (p*l) w).toAdd.2.val : ℕ) : ZMod (p*l)))
  apply Prod.ext
  · simp [nsmul_eq_mul,Nat.cast_mul,ZMod.natCast_zmod_val]
  · simp [nsmul_eq_mul,Nat.cast_mul,ZMod.natCast_zmod_val]

/-- Every m-th power (m=p·l) contracts to an l-th power, because the fine
displacement after p copies preserves the residue in both coordinates. -/
theorem grid_contract_power (p l : ℕ) (hp : 1<p) [NeZero (p*l)]
    (a : Grid (p*l)) (w : Words 2) :
    contractEdges (gridProjection l) (coarseVertex p l) (edgeLabel p l)
      ((trace (gridProjection (p*l)) (w^(p*l))).cost a) =
      (trace (gridProjection l)
        ((contractWord (gridProjection (p*l)) (edgeLabel p l) a (w^p))^l)).cost (coarseVertex p l a) := by
  apply contract_power_block (gridProjection (p*l)) (gridProjection l)
    (coarseVertex p l) (edgeLabel p l) (edgeLabel_endpoint p l hp) a w p l
  intro b i
  rw [map_pow,power_displacement_block]
  exact edgeLabel_block_shift _ _ _ _ b i

def reduceCoord (p l : ℕ) : ZMod (p*l) →+* ZMod l :=
  ZMod.castHom (dvd_mul_left l p) _

def reduceGrid (p l : ℕ) : Grid (p*l) →* Grid l where
  toFun a := Multiplicative.ofAdd (reduceCoord p l a.toAdd.1,reduceCoord p l a.toAdd.2)
  map_one' := by
    change Multiplicative.ofAdd (reduceCoord p l 0,reduceCoord p l 0) = Multiplicative.ofAdd (0,0)
    simp
  map_mul' a b := by
    change Multiplicative.ofAdd (reduceCoord p l (a.toAdd.1+b.toAdd.1),reduceCoord p l (a.toAdd.2+b.toAdd.2)) =
      Multiplicative.ofAdd (reduceCoord p l a.toAdd.1+reduceCoord p l b.toAdd.1,
        reduceCoord p l a.toAdd.2+reduceCoord p l b.toAdd.2)
    simp [map_add]

theorem reduceGrid_projection (p l : ℕ) (w : Words 2) :
    reduceGrid p l (gridProjection (p*l) w) = gridProjection l w := by
  have he : (reduceGrid p l).comp (gridProjection (p*l)) = gridProjection l := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · simp [reduceGrid,gridProjection_x]
    · simp [reduceGrid,gridProjection_y]
  exact DFunLike.congr_fun he w

theorem coarseVertex_power_shift (p l : ℕ) (hp : 0<p) [NeZero (p*l)]
    (a : Grid (p*l)) (w : Words 2) :
    coarseVertex p l (a*(gridProjection (p*l) w)^p) =
      coarseVertex p l a*gridProjection l w := by
  rw [power_displacement_block, ← reduceGrid_projection p l w]
  change Multiplicative.ofAdd
    (coarseCoord p l (a.toAdd.1+(p*(gridProjection (p*l) w).toAdd.1.val : ℕ)),
     coarseCoord p l (a.toAdd.2+(p*(gridProjection (p*l) w).toAdd.2.val : ℕ))) =
      Multiplicative.ofAdd
    (coarseCoord p l a.toAdd.1+reduceCoord p l (gridProjection (p*l) w).toAdd.1,
     coarseCoord p l a.toAdd.2+reduceCoord p l (gridProjection (p*l) w).toAdd.2)
  have he (x : ZMod (p*l)) : reduceCoord p l x = (x.val : ZMod l) := by
    calc
      _ = reduceCoord p l (x.val : ZMod (p*l)) := by rw [ZMod.natCast_zmod_val]
      _ = _ := map_natCast _ _
  rw [add_comm a.toAdd.1,add_comm a.toAdd.2,coarseCoord_shift p l hp,coarseCoord_shift p l hp,
    he,he]
  simp [add_comm]

/-- The l-power reached by contracting a fine m-power has exactly the
lower displacement of the original word, even if its path has changed. -/
theorem contract_block_displacement (p l : ℕ) (hp : 1<p) [NeZero (p*l)]
    (a : Grid (p*l)) (w : Words 2) :
    gridProjection l (contractWord (gridProjection (p*l)) (edgeLabel p l) a (w^p)) =
      gridProjection l w := by
  have h := contractWord_endpoint (gridProjection (p*l)) (gridProjection l)
    (coarseVertex p l) (edgeLabel p l) (edgeLabel_endpoint p l hp) a (w^p)
  rw [map_pow, coarseVertex_power_shift p l (by omega)] at h
  exact (mul_left_cancel h).symm

end GridContraction
end BurnsideRankTwo
