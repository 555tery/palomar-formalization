module

public import BurnsideRankTwo.SignedProjectionKernel
public import BurnsideRankTwo.GraphSaturationArrayBridge
public import BurnsideRankTwo.RankTwoVerifiedNormTransfer

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

/-- The exact scalar transfer applied to both signed edge coefficient arrays.
This proves only coefficient descent; descent of the cycle boundary and the
lower contraction to F remain separate obligations. -/
theorem signed_norm_arrays_descend (p k : ℕ) [Fact p.Prime]
    (e : Edges (Binary.A (p^(k+2))) 2)
    (hz : signedChartQProjection p (k+1) e = 0)
    (hx : (binaryEdgeArray (p^(k+2)) e).1 ∈
      weightedNormLattice (p^(k+2)) (cyclicNormFamily (NormPlane p (k+2))))
    (hy : (binaryEdgeArray (p^(k+2)) e).2 ∈
      weightedNormLattice (p^(k+2)) (cyclicNormFamily (NormPlane p (k+2)))) :
    ∃ x y,
      x ∈ weightedNormLattice (p^k) (inflatedCyclicFamily p k Fact.out) ∧
      y ∈ weightedNormLattice (p^k) (inflatedCyclicFamily p k Fact.out) ∧
      periodicPullback (reducePlane p (k+1)) x = (binaryEdgeArray (p^(k+2)) e).1 ∧
      periodicPullback (reducePlane p (k+1)) y = (binaryEdgeArray (p^(k+2)) e).2 := by
  have hp1 : (binaryEdgeArray (p^(k+2)) e).1 ∈ periodicFunctions (reducePlane p (k+1)) := by
    rw [← signedScalarQProjection_ker p (k+1)]
    change signedScalarQProjection p (k+1) (binaryEdgeArray (p^(k+2)) e).1 = 0
    funext i
    have hh := congrFun hz i
    rw [signedChartQProjection_binaryEdgeArray] at hh
    exact congrArg Prod.fst hh
  have hp2 : (binaryEdgeArray (p^(k+2)) e).2 ∈ periodicFunctions (reducePlane p (k+1)) := by
    rw [← signedScalarQProjection_ker p (k+1)]
    change signedScalarQProjection p (k+1) (binaryEdgeArray (p^(k+2)) e).2 = 0
    funext i
    have hh := congrFun hz i
    rw [signedChartQProjection_binaryEdgeArray] at hh
    exact congrArg Prod.snd hh
  have h1 := (rank_two_full_norm_transfer_verified p k).le ⟨hx,hp1⟩
  have h2 := (rank_two_full_norm_transfer_verified p k).le ⟨hy,hp2⟩
  obtain ⟨x,hx',hxe⟩ := h1
  obtain ⟨y,hy',hye⟩ := h2
  exact ⟨x,y,hx',hy',hxe,hye⟩

#print axioms signed_norm_arrays_descend

end BurnsideRankTwo
