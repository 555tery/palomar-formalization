module

public import BurnsideRankTwo.SignedProductBoundaryIndex
public import BurnsideRankTwo.GridArrayBoundary
public import BurnsideRankTwo.SignedProjectionBoundary
public import BurnsideRankTwo.SignedOmegaIndex
public import BurnsideRankTwo.PrimeSignedScalarIndex
public import BurnsideRankTwo.PrimePeriodicGraph

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem gridIntBoundary_eq_torusForwardBoundary (n : ℕ) [NeZero n] :
    gridIntBoundary n=torusForwardBoundary n := by
  apply AddMonoidHom.ext
  intro z
  funext v
  change z.1 (v+(1,0))-z.1 v+(z.2 (v+(0,1))-z.2 v) =
    z.1 (v.1+1,v.2)-z.1 v+(z.2 (v.1,v.2+1)-z.2 v)
  have hx : v+(1,0)=(v.1+1,v.2) := Prod.ext rfl (add_zero _)
  have hy : v+(0,1)=(v.1,v.2+1) := Prod.ext (add_zero _) rfl
  rw [hx,hy]

theorem signedProductBoundary_commutes (p k : ℕ) [Fact p.Prime] :
    (signedProductBoundary p k).comp (pairedProjection (signedScalarQProjection p k)) =
      (signedScalarQProjection p k).comp (torusForwardBoundary (p^(k+1))) := by
  classical
  have hζ := Complex.isPrimitiveRoot_exp (p^(k+1)) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  apply AddMonoidHom.ext
  intro z
  obtain ⟨e,rfl⟩ := (binaryEdgeArray (p^(k+1))).surjective z
  funext i
  change signedProductBoundary p k (signedPairGraphProjection p k e) i =
    signedScalarQProjection p k (torusForwardBoundary (p^(k+1)) (binaryEdgeArray (p^(k+1)) e)) i
  rw [signedProductBoundary_apply,signedPairGraphProjection_apply,
    signed_projection_boundary_commutes p k Fact.out hζ,
    signedVertexQProjection_binaryVertexArray,
    ← gridIntBoundary_eq_torusForwardBoundary,← grid_edgeBoundary_transport]
  rfl

theorem signedPairGraphProjection_cycles (p k : ℕ) [Fact p.Prime] :
    (analyticCycleLattice (p^(k+1))).map (signedPairGraphProjection p k) =
      (signedScalarQProjection p k).range.prod (signedScalarQProjection p k).range ⊓
        (signedProductBoundary p k).ker := by
  classical
  rw [signedPairGraphProjection,← AddSubgroup.map_map,grid_cycleLattice_transport,
    gridIntBoundary_eq_torusForwardBoundary]
  exact projected_torus_kernel_exact (p^(k+1)) (p^k) p (Fact.out : p.Prime).ne_zero
    (reduceRing p k).toAddMonoidHom (reduceRing_surjective p k) (map_one (reduceRing p k))
    (reduction_fiber_card p k Fact.out) (signedScalarQProjection p k)
    (signedProductBoundary p k) (signedScalarQProjection_ker p k) (signedProductBoundary_commutes p k)

theorem signedActualGraphTopExponent (p k T : ℕ) [Fact p.Prime]
    (hscalar : ((directionSum (directionLine (R := ZMod (p^(k+1))))).map
      (signedScalarQProjection p k)).relIndex (signedScalarQProjection p k).range=p^T) :
    (p+1)*p^k-2≤T ∧
    ((analyticRelationLattice (p^(k+1))).map (signedPairGraphProjection p k)).relIndex
        ((analyticCycleLattice (p^(k+1))).map (signedPairGraphProjection p k)) =
      p^(T-((p+1)*p^k-2)) := by
  classical
  have hp : p.Prime := Fact.out
  have hP : 2≤(p+1)*p^k := by
    calc
      2 ≤ p+1 := hp.two_le.trans (Nat.le_succ p)
      _ = (p+1)*1 := by simp
      _ ≤ (p+1)*p^k := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (pow_pos hp.pos k))
  have hS : ((analyticRelationLattice (p^(k+1))).map (signedPairGraphProjection p k)) ≤
      (signedScalarQProjection p k).range.prod (signedScalarQProjection p k).range ⊓
        (signedProductBoundary p k).ker := by
    rw [← signedPairGraphProjection_cycles]
    exact AddSubgroup.map_mono (analyticRelationLattice_le (p^(k+1)))
  rw [signedPairGraphProjection_cycles p k]
  exact projected_torus_graph_exponent (p^(k+1)) (p^k) p ((p+1)*p^k) T hp hP
    (reduceRing p k).toAddMonoidHom (reduceRing_surjective p k)
    (reduction_fiber_card p k hp) (signedScalarQProjection p k) (signedProductBoundary p k)
    (signedScalarQProjection_ker p k) (signedProductBoundary_commutes p k)
    _ _ (signedScalarQProjection_range_index_ne_zero p k) (AddSubgroup.map_le_range _ _) hS
    (signedPrimitive_scaling_index_comparison p k) (signedProductBoundary_index p k) hscalar

theorem prime_graph_paired_projection_index (p : ℕ) [Fact p.Prime] :
    (analyticRelationLattice (p^(0+1))).relIndex (analyticCycleLattice (p^(0+1))) =
      ((analyticRelationLattice (p^(0+1))).map (signedPairGraphProjection p 0)).relIndex
        ((analyticCycleLattice (p^(0+1))).map (signedPairGraphProjection p 0)) := by
  have hk : (signedPairGraphProjection p 0).ker ≤ analyticRelationLattice (p^(0+1)) := by
    rw [signedPairGraphProjection_ker]
    exact prime_projection_kernel_le_relation p
  have hs := analyticRelationLattice_le (p^(0+1))
  rw [relative_projection_index (signedPairGraphProjection p 0) _ _ hs]
  have he : analyticRelationLattice (p^(0+1)) ⊓ (signedPairGraphProjection p 0).ker =
      analyticCycleLattice (p^(0+1)) ⊓ (signedPairGraphProjection p 0).ker := by
    rw [inf_eq_right.mpr hk,inf_eq_right.mpr (hk.trans hs)]
  rw [he,AddSubgroup.relIndex_self,mul_one]

theorem prime_actual_graph_index (p : ℕ) [Fact p.Prime] :
    (analyticRelationLattice (p^(0+1))).relIndex (analyticCycleLattice (p^(0+1))) =
      p^((p-1)*(p-2)/2) := by
  have hp : p.Prime := Fact.out
  rw [prime_graph_paired_projection_index]
  have hh := (signedActualGraphTopExponent p 0 (p*(p-1)/2) (prime_signedScalarQ_index p)).2
  rw [hh]
  congr 1
  have he : p*(p-1)=(p-1)*(p-2)+2*(p-1) := by
    calc
      p*(p-1) = (p-2+2)*(p-1) := by rw [Nat.sub_add_cancel hp.two_le]
      _ = _ := by ring
  simp only [pow_zero,mul_one]
  omega

#print axioms signedActualGraphTopExponent
#print axioms prime_actual_graph_index

end BurnsideRankTwo
