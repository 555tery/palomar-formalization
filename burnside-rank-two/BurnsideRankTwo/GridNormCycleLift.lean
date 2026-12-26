module

public import BurnsideRankTwo.GridCycleGeneration
public import BurnsideRankTwo.ScalarSquareLift

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

theorem grid_delta_expand (n : ℕ) [NeZero n] (f : ZMod n → ℤ) :
    f = ∑ a : ZMod n, f a • intPointDelta a := by
  classical
  funext x
  rw [Finset.sum_apply,Finset.sum_eq_single x]
  · simp [intPointDelta]
  · intro a _ ha; simp [intPointDelta,Ne.symm ha]
  · simp

theorem gridXAxis_all_relation (n : ℕ) [NeZero n] (f : ZMod n → ℤ) :
    gridXAxis n f ∈ gridRelationLattice n := by
  classical
  rw [grid_delta_expand n f,map_sum]
  apply AddSubgroup.sum_mem
  intro a _
  rw [map_zsmul]
  exact (gridRelationLattice n).zsmul_mem (grid_xaxis_relation n a) (f a)

theorem gridYAxis_all_relation (n : ℕ) [NeZero n] (f : ZMod n → ℤ) :
    gridYAxis n f ∈ gridRelationLattice n := by
  classical
  rw [grid_delta_expand n f,map_sum]
  apply AddSubgroup.sum_mem
  intro a _
  rw [map_zsmul]
  exact (gridRelationLattice n).zsmul_mem (grid_yaxis_relation n a) (f a)

theorem gridArrayNorm_sum (n : ℕ) (t g : Multiplicative (ZMod n × ZMod n))
    (r : ℕ) (z : ((ZMod n × ZMod n) → ℤ) × ((ZMod n × ZMod n) → ℤ)) :
    (∑ j ∈ Finset.range r, shiftArrayPair (t*g^j).toAdd) z =
      ∑ j ∈ Finset.range r, shiftArrayPair (t*g^j).toAdd z := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [Finset.sum_range_succ,AddMonoidHom.add_apply,ih]

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

/-- An l-fold norm of a lower cycle lifts to the upper relation lattice,
provided the corresponding scalar norm is in the indicated inflated ideal.
The remaining scalar premise is discharged by normLattice_along. -/
theorem grid_norm_cycle_lift_of_scalar
    (p k : ℕ) [Fact p.Prime]
    (t g : Multiplicative (NormPlane p (k+1)))
    (f : (NormPlane p (k+1) → ℤ) × (NormPlane p (k+1) → ℤ))
    (hf : f ∈ (gridIntBoundary (p^(k+1))).ker)
    (hscalar : ∀ h : NormPlane p (k+1) → ℤ,
      CoefficientNorm.cyclicNorm coefficientShift (p^k) t g h ∈
        weightedNormLattice (p^k) (inflatedCyclicFamily p k Fact.out)) :
    gridEdgePullback (reducePlane p (k+1))
      (∑ j ∈ Finset.range (p^k), shiftArrayPair (t*g^j).toAdd f) ∈
      gridRelationLattice (p^(k+2)) := by
  classical
  let N : ((NormPlane p (k+1) → ℤ) × (NormPlane p (k+1) → ℤ)) →+
      ((NormPlane p (k+1) → ℤ) × (NormPlane p (k+1) → ℤ)) :=
    ∑ j ∈ Finset.range (p^k), shiftArrayPair (t*g^j).toAdd
  let P := gridEdgePullback (reducePlane p (k+1))
  have hpN (z : (NormPlane p (k+1) → ℤ) × (NormPlane p (k+1) → ℤ)) :
      P (N z) = gridEdgePullback (reducePlane p (k+1))
        (∑ j ∈ Finset.range (p^k), shiftArrayPair (t*g^j).toAdd z) := by
    dsimp only [P,N]
    rw [gridArrayNorm_sum]
  obtain ⟨h,a,b,hf'⟩ := grid_cycle_curl_axes (p^(k+1)) f hf
  have hc : P (N (gridCurl (p^(k+1)) h)) ∈ gridRelationLattice (p^(k+2)) := by
    have he : N (gridCurl (p^(k+1)) h) =
        gridCurl (p^(k+1)) (CoefficientNorm.cyclicNorm coefficientShift (p^k) t g h) := by
      rw [CoefficientNorm.cyclicNorm_apply,map_sum]
      dsimp only [N]
      rw [gridArrayNorm_sum]
      apply Finset.sum_congr rfl
      intro j _
      exact (gridCurl_coefficientShift _ _ _).symm
    rw [he]
    exact gridCurl_pullback_mem_relation_of_inflated_norm p k _ (hscalar h)
  have hx : P (N (gridXAxis (p^(k+1)) (intPointDelta 0))) ∈
      gridRelationLattice (p^(k+2)) := by
    rw [hpN]
    rw [map_sum]
    apply AddSubgroup.sum_mem
    intro j _
    change gridXAxis (p^(k+2))
      (fun x => intPointDelta 0 (reduceRing p (k+1) x + (t*g^j).toAdd.2)) ∈ _
    exact gridXAxis_all_relation _ _
  have hy : P (N (gridYAxis (p^(k+1)) b)) ∈ gridRelationLattice (p^(k+2)) := by
    rw [hpN]
    rw [map_sum]
    apply AddSubgroup.sum_mem
    intro j _
    change gridYAxis (p^(k+2))
      (fun x => b (reduceRing p (k+1) x + (t*g^j).toAdd.1)) ∈ _
    exact gridYAxis_all_relation _ _
  rw [← hpN f,hf',map_add,map_add,map_zsmul,map_add,map_add,map_zsmul]
  exact (gridRelationLattice _).add_mem
    ((gridRelationLattice _).add_mem hc ((gridRelationLattice _).zsmul_mem hx a)) hy

#print axioms grid_norm_cycle_lift_of_scalar

end BurnsideRankTwo
