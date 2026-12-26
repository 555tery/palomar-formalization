module

public import BurnsideRankTwo.FiberTraceTransfer

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088
open scoped BigOperators

/-- Glue finite-cover path transfer and a genuine orbit partition.
No unproved assertion about the torus covering is hidden in this lemma. -/
theorem primitive_power_lift_from_cover_orbits (n m p : ℕ)
    [NeZero n] [NeZero m] [Fintype (Binary.A n)] [DecidableEq (Binary.A m)]
    (hn : m*p=n) (φ : Binary.A n →* Binary.A m)
    (π : (ZMod n × ZMod n) → (ZMod m × ZMod m))
    (harray : ∀ e : Edges (Binary.A m) 2,
      binaryEdgeArray n (coverTransfer φ e) = gridEdgePullback π (binaryEdgeArray m e))
    (hproj : φ.comp (Binary.P n) = Binary.P m)
    (w : Words 2) (b : Binary.A m)
    (horbit : ∃ T : Finset (Binary.A n), ∀ F : Binary.A n → Edges (Binary.A n) 2,
      (∑ a : Binary.A n, if φ a=b then F a else 0) =
        ∑ t ∈ T, ∑ j ∈ Finset.range p,
          F (t*((Binary.P n) w)^(m*j))) :
    gridEdgePullback π (binaryEdgeArray m ((trace (Binary.P m) (w^m)).cost b)) ∈
      (analyticRelationLattice n).map (binaryEdgeArray n).toAddMonoidHom := by
  classical
  obtain ⟨T,hT⟩ := horbit
  have hc := coverTransfer_trace (Binary.P n) φ b (w^m)
  rw [hproj] at hc
  change coverTransfer φ ((trace (Binary.P m) (w^m)).cost b) =
    ∑ a : Binary.A n, if φ a=b then (trace (Binary.P n) (w^m)).cost a else 0 at hc
  rw [hT] at hc
  rw [← harray ((trace (Binary.P m) (w^m)).cost b),hc]
  exact ⟨_,power_trace_finite_orbits_mem n m p hn w T,rfl⟩

#print axioms primitive_power_lift_from_cover_orbits

end BurnsideRankTwo
