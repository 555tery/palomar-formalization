module

public import BurnsideRankTwo.SignedChartQuotientSaturation
public import BurnsideRankTwo.EdgeArrayEquiv

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088

theorem signedChartQProjection_binaryEdgeArray (p k : ℕ) [NeZero (p^(k+1))]
    (e : Edges (Binary.A (p^(k+1))) 2) (i : Chart (p^(k+1))) :
    signedChartQProjection p k e i =
      (QuotientAddGroup.mk' _ (cyclicFiberPush (chartLinear i) (binaryEdgeArray (p^(k+1)) e).1),
       QuotientAddGroup.mk' _ (cyclicFiberPush (chartLinear i) (binaryEdgeArray (p^(k+1)) e).2)) := by
  apply signedChartQProjection_via_fibers p k (binaryEdgeArray (p^(k+1))).toAddMonoidHom
  rintro ⟨a,j⟩
  fin_cases j
  · simpa [finiteDelta,intPointDelta,binaryNegGrid] using binaryEdgeArray_basis_x (p^(k+1)) a
  · simpa [finiteDelta,intPointDelta,binaryNegGrid] using binaryEdgeArray_basis_y (p^(k+1)) a

#print axioms signedChartQProjection_binaryEdgeArray

end BurnsideRankTwo
