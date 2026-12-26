module

public import BurnsideRankTwo.SignedScalarSaturation
public import BurnsideRankTwo.SignedFullNormSaturation
public import BurnsideRankTwo.SignedProjectionBoundary

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem signedChartQProjection_cycle_boundary_zero (p k : ℕ) [Fact p.Prime]
    {K : Type} [Field K] [CharZero K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (p^(k+1)))
    (e : Edges (Binary.A (p^(k+1))) 2)
    (he : e ∈ analyticCycleLattice (p^(k+1))) (i : Chart (p^(k+1))) :
    signedChartQBoundary p k i (signedChartQProjection p k e i)=0 := by
  rw [signed_projection_boundary_commutes p k Fact.out hζ,
    show edgeBoundary (Binary.P (p^(k+1))) e=0 from he,map_zero] <;> rfl

theorem signedChartQBoundary_nsmul_zero (p k : ℕ) [Fact p.Prime]
    {K : Type} [Field K] [CharZero K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (p^(k+1)))
    (i : Chart (p^(k+1))) (v : RootCyclicQ p k × RootCyclicQ p k)
    (hv : signedChartQBoundary p k i (p^(k+1) • v)=0) :
    signedChartQBoundary p k i v=0 := by
  have hscale : signedChartQBoundary p k i (p^(k+1) • v) =
      p^(k+1) • signedChartQBoundary p k i v := by
    rcases i with c|c
    · change cyclicQuotientBoundary (p^(k+1)) (-c).val (reduceRing p k).toAddMonoidHom
        (p^(k+1) • v) = _
      rw [map_nsmul] <;> rfl
    · change cyclicQuotientBoundary (p^(k+1)) (-c.val).val (reduceRing p k).toAddMonoidHom
        (p^(k+1) • (v.2,v.1)) = _
      rw [map_nsmul]
      rfl
  rw [hscale] at hv
  apply cyclicQuotientEvalReverse_injective p k Fact.out hζ
  rw [map_zero]
  have hh := congrArg (cyclicQuotientEvalReverse p k Fact.out hζ) hv
  rw [map_nsmul,map_zero] at hh
  have hn : (↑(p^(k+1)) : RootIntegerRing ζ) ≠ 0 := by
    exact_mod_cast pow_ne_zero (k+1) (Fact.out : p.Prime).ne_zero
  rw [nsmul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left hn

theorem signed_graph_cycle_projection_of_scalar_image (p k : ℕ) [Fact p.Prime]
    {K : Type} [Field K] [CharZero K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (p^(k+1)))
    (e : Edges (Binary.A (p^(k+1))) 2)
    (he : e ∈ analyticCycleLattice (p^(k+1)))
    (hx : signedScalarQProjection p k (binaryEdgeArray (p^(k+1)) e).1 ∈
      (directionSum (directionLine (R := ZMod (p^(k+1))))).map (signedScalarQProjection p k))
    (hy : signedScalarQProjection p k (binaryEdgeArray (p^(k+1)) e).2 ∈
      (directionSum (directionLine (R := ZMod (p^(k+1))))).map (signedScalarQProjection p k)) :
    signedChartQProjection p k e ∈
      (analyticRelationLattice (p^(k+1))).map (signedChartQProjection p k) := by
  classical
  obtain ⟨X,hX⟩ := (signedScalarQ_saturation p k _).mp hx
  obtain ⟨Y,hY⟩ := (signedScalarQ_saturation p k _).mp hy
  apply (signedChartQ_saturation p k Fact.out hζ _).2
  intro i
  have hxy : p^(k+1) • (X i,Y i) = signedChartQProjection p k e i := by
    rw [signedChartQProjection_binaryEdgeArray]
    exact Prod.ext (congrFun hX i) (congrFun hY i)
  refine ⟨(X i,Y i),?_,hxy⟩
  apply signedChartQBoundary_nsmul_zero p k hζ i
  rw [hxy]
  exact signedChartQProjection_cycle_boundary_zero p k hζ e he i

theorem signed_graph_cycle_projection_of_full_norm (p k : ℕ) [Fact p.Prime]
    {K : Type} [Field K] [CharZero K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (p^(k+1)))
    (e : Edges (Binary.A (p^(k+1))) 2)
    (he : e ∈ analyticCycleLattice (p^(k+1)))
    (hx : (binaryEdgeArray (p^(k+1)) e).1 ∈ weightedNormLattice (p^(k+1))
        (cyclicNormFamily (NormPlane p (k+1))))
    (hy : (binaryEdgeArray (p^(k+1)) e).2 ∈ weightedNormLattice (p^(k+1))
        (cyclicNormFamily (NormPlane p (k+1)))) :
    signedChartQProjection p k e ∈
      (analyticRelationLattice (p^(k+1))).map (signedChartQProjection p k) := by
  apply signed_graph_cycle_projection_of_scalar_image p k hζ e he
  · rw [← signedScalarQProjection_full_norm_map]
    exact ⟨_,hx,rfl⟩
  · rw [← signedScalarQProjection_full_norm_map]
    exact ⟨_,hy,rfl⟩

#print axioms signed_graph_cycle_projection_of_full_norm

end BurnsideRankTwo
