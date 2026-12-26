module

public import BurnsideRankTwo.PrimitiveLiftBridge
public import BurnsideRankTwo.BinaryPrimitiveFiberOrbits
public import BurnsideRankTwo.FiberTraceArray

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088
open scoped BigOperators

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

/-- The literal periodic lift of a lower primitive power chain is an
upper Burnside relation, matching the primitive case of log55 §3. -/
theorem primitive_power_pullback (p k : ℕ) [Fact p.Prime]
    [Fintype (Binary.A (p^(k+2)))] [DecidableEq (Binary.A (p^(k+1)))]
    (w : Words 2) (b : Binary.A (p^(k+1)))
    (hg : IsUnit (Binary.xy ((Binary.P (p^(k+1))) w)).1 ∨
      IsUnit (Binary.xy ((Binary.P (p^(k+1))) w)).2) :
    gridEdgePullback (reducePlane p (k+1))
      (binaryEdgeArray (p^(k+1)) ((trace (Binary.P (p^(k+1))) (w^(p^(k+1)))).cost b)) ∈
        (analyticRelationLattice (p^(k+2))).map
          (binaryEdgeArray (p^(k+2))).toAddMonoidHom := by
  classical
  have hn : p^(k+1)*p = p^(k+2) := by
    simpa only [show k+2=(k+1)+1 by omega] using (pow_succ p (k+1)).symm
  have hp := binaryReducePlane_projection p (k+1)
  have he := DFunLike.congr_fun hp w
  change binaryReducePlane p (k+1) ((Binary.P (p^(k+2))) w) =
    (Binary.P (p^(k+1))) w at he
  have hg' : IsUnit (Binary.xy (binaryReducePlane p (k+1)
        ((Binary.P (p^(k+2))) w))).1 ∨
      IsUnit (Binary.xy (binaryReducePlane p (k+1)
        ((Binary.P (p^(k+2))) w))).2 := by rw [he]; exact hg
  have ho := binary_primitive_fiber_orbit_sum p k ((Binary.P (p^(k+2))) w) hg' b
    (M := Edges (Binary.A (p^(k+2))) 2)
  apply primitive_power_lift_from_cover_orbits (p^(k+2)) (p^(k+1)) p hn
    (binaryReducePlane p (k+1)) (reducePlane p (k+1))
  · intro e
    exact coverTransfer_array (p^(k+2)) (p^(k+1)) _ _
      (binaryReducePlane_negGrid p (k+1)) e
  · exact hp
  · exact ho

#print axioms primitive_power_pullback

end BurnsideRankTwo
