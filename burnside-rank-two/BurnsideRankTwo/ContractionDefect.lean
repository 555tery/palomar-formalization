module

public import BurnsideRankTwo.GraphContractionIndices

@[expose] public section

namespace BurnsideRankTwo
namespace ChainCoordinates

/-- The two product decompositions in log55 §3(4) imply the vanishing of
the fine induced defect when the lower defect vanishes. -/
theorem induced_defect_le_of_lower (p l : ℕ) (hp : 1 < p)
    [NeZero p] [NeZero l] [NeZero (p*l)]
    (hzero : coarseIntersection l ≤ gridLowerRelations l) :
    fineInducedIntersection p l ≤ fineInducedRelations p l := by
  intro z hz
  let e := actualCycleEquiv p l hp
  have hi : e z ∈ (coarseIntersection l).prod (extraNorm p l) := by
    rw [← fineInducedIntersection_split p l hp]
    exact ⟨z,hz,rfl⟩
  have hr : e z ∈ (gridLowerRelations l).prod (extraNorm p l) :=
    ⟨hzero hi.1,hi.2⟩
  rw [← fineInducedRelations_split p l hp] at hr
  obtain ⟨w,hw,he⟩ := hr
  have h : w = z := e.injective he
  simpa [h] using hw

#print axioms induced_defect_le_of_lower

end ChainCoordinates
end BurnsideRankTwo
