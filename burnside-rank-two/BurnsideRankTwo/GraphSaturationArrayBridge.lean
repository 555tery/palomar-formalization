module

public import BurnsideRankTwo.SignedChartQuotientSaturation
public import BurnsideRankTwo.EdgeArrayEquiv

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088

theorem intPointDelta_eq_finiteDelta {X : Type} (a : X) :
    intPointDelta a = finiteDelta a := by
  classical
  funext x
  by_cases h : x=a <;> simp [intPointDelta,finiteDelta,h]

theorem signedChartQProjection_binaryEdgeArray (p k : ℕ) [NeZero (p^(k+1))]
    (e : Edges (Binary.A (p^(k+1))) 2) (i : Chart (p^(k+1))) :
    signedChartQProjection p k e i =
      (QuotientAddGroup.mk' _ (cyclicFiberPush (chartLinear i) (binaryEdgeArray (p^(k+1)) e).1),
       QuotientAddGroup.mk' _ (cyclicFiberPush (chartLinear i) (binaryEdgeArray (p^(k+1)) e).2)) := by
  apply signedChartQProjection_via_fibers p k (binaryEdgeArray (p^(k+1))).toAddMonoidHom
  rintro ⟨a,j⟩
  fin_cases j
  · change binaryEdgeArray (p^(k+1)) (FreeAbelianGroup.of (a,(0 : Fin 2))) = (finiteDelta (-Binary.xy a),0)
    rw [binaryEdgeArray_basis_x,intPointDelta_eq_finiteDelta]
    rfl
  · change binaryEdgeArray (p^(k+1)) (FreeAbelianGroup.of (a,(1 : Fin 2))) = (0,finiteDelta (-Binary.xy a))
    rw [binaryEdgeArray_basis_y,intPointDelta_eq_finiteDelta]
    rfl

#print axioms signedChartQProjection_binaryEdgeArray

end BurnsideRankTwo
