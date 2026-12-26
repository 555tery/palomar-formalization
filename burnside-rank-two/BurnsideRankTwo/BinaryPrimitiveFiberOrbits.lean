module

public import BurnsideRankTwo.PrimitiveFiberOrbits
public import BurnsideRankTwo.EdgeArrayShift

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088
open scoped BigOperators

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

noncomputable def binaryReducePlane (p k : ℕ) [Fact p.Prime] :
    Binary.A (p^(k+1)) →* Binary.A (p^k) where
  toFun a := (Binary.grid (p^k)).symm (reducePlane p k (Binary.xy a))
  map_one' := by
    apply (Binary.grid (p^k)).injective
    rw [Equiv.apply_symm_apply]
    change reducePlane p k (Binary.xy (1 : Binary.A (p^(k+1)))) = Binary.xy (1 : Binary.A (p^k))
    simp
  map_mul' a b := by
    apply (Binary.grid (p^k)).injective
    rw [Equiv.apply_symm_apply]
    change reducePlane p k (Binary.xy (a*b)) =
      Binary.xy ((Binary.grid (p^k)).symm (reducePlane p k (Binary.xy a)) *
        (Binary.grid (p^k)).symm (reducePlane p k (Binary.xy b)))
    rw [Binary.xy_mul,Binary.xy_mul,map_add]
    change _ = (Binary.grid (p^k)) ((Binary.grid (p^k)).symm _) +
      (Binary.grid (p^k)) ((Binary.grid (p^k)).symm _)
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem binaryReducePlane_xy (p k : ℕ) [Fact p.Prime] (a : Binary.A (p^(k+1))) :
    Binary.xy (binaryReducePlane p k a) = reducePlane p k (Binary.xy a) :=
  (Binary.grid (p^k)).apply_symm_apply _

theorem binaryReducePlane_surjective (p k : ℕ) [Fact p.Prime] :
    Function.Surjective (binaryReducePlane p k) := by
  intro b
  obtain ⟨a,ha⟩ := reducePlane_surjective p k (Binary.xy b)
  refine ⟨(Binary.grid (p^(k+1))).symm a,?_⟩
  apply (Binary.grid (p^k)).injective
  change Binary.xy (binaryReducePlane p k ((Binary.grid (p^(k+1))).symm a)) = Binary.xy b
  rw [binaryReducePlane_xy]
  change reducePlane p k ((Binary.grid (p^(k+1))) ((Binary.grid (p^(k+1))).symm a)) = _
  rw [Equiv.apply_symm_apply,ha]

theorem binaryReducePlane_projection (p k : ℕ) [Fact p.Prime] :
    (binaryReducePlane p k).comp (Binary.P (p^(k+1))) = Binary.P (p^k) := by
  apply FreeGroup.ext_hom
  intro i
  apply (Binary.grid (p^k)).injective
  fin_cases i
  · change Binary.xy (binaryReducePlane p k (Binary.X (p^(k+1)))) = Binary.xy (Binary.X (p^k))
    rw [binaryReducePlane_xy,Binary.xy_X,Binary.xy_X]
    simp [reducePlane]
  · change Binary.xy (binaryReducePlane p k (Binary.Y (p^(k+1)))) = Binary.xy (Binary.Y (p^k))
    rw [binaryReducePlane_xy,Binary.xy_Y,Binary.xy_Y]
    simp [reducePlane]

theorem binaryReducePlane_negGrid (p k : ℕ) [Fact p.Prime] (a : Binary.A (p^(k+1))) :
    reducePlane p k (binaryNegGrid (p^(k+1)) a) = binaryNegGrid (p^k) (binaryReducePlane p k a) := by
  change reducePlane p k (-Binary.xy a) = -Binary.xy (binaryReducePlane p k a)
  rw [map_neg,binaryReducePlane_xy]

theorem binary_primitive_fiber_orbit_sum (p k : ℕ) [Fact p.Prime]
    [Fintype (Binary.A (p^(k+2)))] [DecidableEq (Binary.A (p^(k+1)))]
    (g : Binary.A (p^(k+2)))
    (hg : IsUnit (Binary.xy (binaryReducePlane p (k+1) g)).1 ∨
      IsUnit (Binary.xy (binaryReducePlane p (k+1) g)).2)
    (b : Binary.A (p^(k+1)))
    {M : Type*} [AddCommMonoid M] :
    ∃ T : Finset (Binary.A (p^(k+2))), ∀ F : Binary.A (p^(k+2)) → M,
      (∑ a : Binary.A (p^(k+2)), if binaryReducePlane p (k+1) a=b then F a else 0) =
        ∑ t ∈ T, ∑ j ∈ Finset.range p, F (t*g^(p^(k+1)*j)) := by
  classical
  rw [binaryReducePlane_xy] at hg
  let e := Binary.grid (p^(k+2))
  obtain ⟨T,hT⟩ := primitive_fiber_orbit_sum p k (Binary.xy g) hg (Binary.xy b) (M:=M)
  refine ⟨T.map e.symm.toEmbedding,?_⟩
  intro F
  rw [Finset.sum_map]
  have hfib (a : Binary.A (p^(k+2))) :
      binaryReducePlane p (k+1) a=b ↔ reducePlane p (k+1) (Binary.xy a)=Binary.xy b := by
    constructor
    · intro he
      rw [← binaryReducePlane_xy,he]
    · intro he
      apply (Binary.grid (p^(k+1))).injective
      exact (binaryReducePlane_xy p (k+1) a).trans he
  calc
    _ = ∑ a : NormPlane p (k+2), if reducePlane p (k+1) a=Binary.xy b then F (e.symm a) else 0 := by
      apply Fintype.sum_equiv e
      intro a
      change (if binaryReducePlane p (k+1) a=b then F a else 0) =
        (if reducePlane p (k+1) (Binary.xy a)=Binary.xy b then F (e.symm (e a)) else 0)
      rw [e.symm_apply_apply]
      by_cases h : binaryReducePlane p (k+1) a=b
      · rw [if_pos h,if_pos ((hfib a).mp h)]
      · rw [if_neg h,if_neg (fun he => h ((hfib a).mpr he))]
    _ = ∑ t ∈ T, ∑ j ∈ Finset.range p, F (e.symm (t+j • (p^(k+1) • Binary.xy g))) :=
      hT (fun a => F (e.symm a))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      apply e.injective
      rw [e.apply_symm_apply]
      change t + j • (p^(k+1) • Binary.xy g) = Binary.xy (e.symm t * g^(p^(k+1)*j))
      have hpw : Binary.xy (g^(p^(k+1)*j)) = (p^(k+1)*j) • Binary.xy g := by
        simp [Binary.xy]
      rw [Binary.xy_mul,hpw]
      change t + j • (p^(k+1) • Binary.xy g) = e (e.symm t) + (p^(k+1)*j) • Binary.xy g
      rw [e.apply_symm_apply,smul_smul,mul_comm j]

#print axioms binaryReducePlane_projection
#print axioms binaryReducePlane_negGrid
#print axioms binary_primitive_fiber_orbit_sum

end BurnsideRankTwo
