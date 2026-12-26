module

public import BurnsideRankTwo.SignedScalarSaturation
public import BurnsideRankTwo.PrimeNormBase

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
  apply (signedChartQBoundary_zero_iff_characterCycle p k Fact.out hζ i _).2
  rw [signedChartQProjection_eval]
  change _ = 0
  rw [← char_boundary_eval]
  rw [show edgeBoundary (Binary.P (p^(k+1))) e=0 from he,map_zero]

theorem signedChartQBoundary_nsmul_zero (p k : ℕ) [Fact p.Prime]
    {K : Type} [Field K] [CharZero K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (p^(k+1)))
    (i : Chart (p^(k+1))) (v : RootCyclicQ p k × RootCyclicQ p k)
    (hv : signedChartQBoundary p k i (p^(k+1) • v)=0) :
    signedChartQBoundary p k i v=0 := by
  rw [map_nsmul] at hv
  apply cyclicQuotientEvalReverse_injective p k Fact.out hζ
  rw [map_zero]
  have hh := congrArg (cyclicQuotientEvalReverse p k Fact.out hζ) hv
  rw [map_nsmul,map_zero] at hh
  have hn : (↑(p^(k+1)) : RootIntegerRing ζ) ≠ 0 := by
    exact_mod_cast pow_ne_zero (k+1) (Fact.out : p.Prime).ne_zero
  rw [nsmul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left hn

theorem signed_graph_cycle_projection_of_primitive_norm (p k : ℕ) [Fact p.Prime]
    {K : Type} [Field K] [CharZero K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (p^(k+1)))
    (e : Edges (Binary.A (p^(k+1))) 2)
    (he : e ∈ analyticCycleLattice (p^(k+1)))
    (hx : (binaryEdgeArray (p^(k+1)) e).1 ∈ directionSum (directionLine (R := ZMod (p^(k+1)))))
    (hy : (binaryEdgeArray (p^(k+1)) e).2 ∈ directionSum (directionLine (R := ZMod (p^(k+1))))) :
    signedChartQProjection p k e ∈
      (analyticRelationLattice (p^(k+1))).map (signedChartQProjection p k) := by
  classical
  obtain ⟨X,hX⟩ := (signedScalarQ_saturation p k _).mp ⟨_,hx,rfl⟩
  obtain ⟨Y,hY⟩ := (signedScalarQ_saturation p k _).mp ⟨_,hy,rfl⟩
  apply (signedChartQ_saturation p k Fact.out hζ _).2
  intro i
  have hxy : p^(k+1) • (X i,Y i) = signedChartQProjection p k e i := by
    rw [signedChartQProjection_binaryEdgeArray]
    exact Prod.ext (congrFun hX i) (congrFun hY i)
  refine ⟨(X i,Y i),?_,hxy⟩
  apply signedChartQBoundary_nsmul_zero p k hζ i
  rw [hxy]
  exact signedChartQProjection_cycle_boundary_zero p k hζ e he i

theorem prime_graph_defect_vanishes (p : ℕ) [Fact p.Prime]
    (e : Edges (Binary.A (p^(0+1))) 2)
    (he : e ∈ analyticCycleLattice (p^(0+1)))
    (hx : (binaryEdgeArray (p^(0+1)) e).1 ∈ weightedNormLattice (p^(0+1))
        (cyclicNormFamily (NormPlane p (0+1))))
    (hy : (binaryEdgeArray (p^(0+1)) e).2 ∈ weightedNormLattice (p^(0+1))
        (cyclicNormFamily (NormPlane p (0+1)))) :
    e ∈ analyticRelationLattice (p^(0+1)) := by
  classical
  rw [prime_full_norm_eq_directionSum] at hx hy
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p^(0+1) : ℕ))
  have hζ : IsPrimitiveRoot ζ (p^(0+1)) :=
    Complex.isPrimitiveRoot_exp _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  obtain ⟨r,hr,hproj⟩ := signed_graph_cycle_projection_of_primitive_norm p 0 hζ e he hx hy
  have hker : e-r ∈ (signedChartQProjection p 0).ker := by
    change signedChartQProjection p 0 (e-r)=0
    rw [map_sub,hproj,sub_self]
  have hmem := (analyticRelationLattice (p^(0+1))).add_mem
    (prime_projection_kernel_le_relation p hker) hr
  simpa using hmem

#print axioms prime_graph_defect_vanishes

end BurnsideRankTwo
