module

public import BurnsideRankTwo.WeightedNormLattice

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Finite A] [Finite B]

theorem exact_norm_lattice_decomposition {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : A →+ B) (hq : Function.Surjective q)
    (H : ι → AddSubgroup A) (H' : κ → AddSubgroup B)
    (n l : ℕ) (S : Set (AddSubgroup A)) (S' : Set (AddSubgroup B))
    (hP : directionSum H ≤ weightedNormLattice n S)
    (hinter : directionSum H ⊓ periodicFunctions q =
      (directionSum H').map (periodicPullback q))
    (hupper : ∀ K ∈ S, weightedNorm n K ∈ directionSum H ∨
      ∃ r ∈ weightedNormLattice l S',
        normCorrection n H K = periodicPullback q r)
    (hlower : ∀ K' ∈ S', ∃ K ∈ S, ∃ v ∈ directionSum H',
      normCorrection n H K = periodicPullback q (weightedNorm l K' - v)) :
    weightedNormLattice n S =
      directionSum H ⊔ (weightedNormLattice l S').map (periodicPullback q) := by
  have hpullprim (v : B → ℤ) (hv : v ∈ directionSum H') :
      periodicPullback q v ∈ directionSum H := by
    have hm : periodicPullback q v ∈ (directionSum H').map (periodicPullback q) :=
      ⟨v,hv,rfl⟩
    rw [← hinter] at hm
    exact hm.1
  apply le_antisymm
  · rw [weightedNormLattice, AddSubgroup.closure_le]
    rintro f ⟨K,hK,a,rfl⟩
    rcases hupper K hK with hp | ⟨r,hr,he⟩
    · exact (show directionSum H ≤ directionSum H ⊔
        (weightedNormLattice l S').map (periodicPullback q) from le_sup_left)
        (directionSum_translate H a _ hp)
    · have hnorm : weightedNorm n K =
          (∑ i : ι, selectedPrimitive H K i) + periodicPullback q r := by
        rw [← he,normCorrection]
        abel
      rw [hnorm]
      refine AddSubgroup.mem_sup.mpr ⟨translateArray a (∑ i : ι, selectedPrimitive H K i), ?_,
        periodicPullback q (translateArray (q a) r), ?_, ?_⟩
      · exact directionSum_translate H a _ (selectedPrimitive_sum_mem H K)
      · exact ⟨_,weightedNormLattice_translate l S' _ _ hr,rfl⟩
      · rw [pullback_translate]
        rfl
  · rw [sup_le_iff]
    refine ⟨hP,?_⟩
    rw [AddSubgroup.map_le_iff_le_comap, weightedNormLattice, AddSubgroup.closure_le]
    rintro f ⟨K',hK',b,rfl⟩
    obtain ⟨K,hK,v,hv,he⟩ := hlower K' hK'
    have hcor : normCorrection n H K ∈ weightedNormLattice n S := by
      unfold normCorrection
      apply (weightedNormLattice n S).sub_mem
      · have hh := weightedNormLattice_gen n S K hK 0
        simpa only [translateArray_zero] using hh
      · exact hP (selectedPrimitive_sum_mem H K)
    have htr : periodicPullback q (weightedNorm l K') ∈ weightedNormLattice n S := by
      have hh := (weightedNormLattice n S).add_mem hcor (hP (hpullprim v hv))
      rw [he,map_sub,sub_add_cancel] at hh
      exact hh
    obtain ⟨a,rfl⟩ := hq b
    change periodicPullback q (translateArray (q a) (weightedNorm l K')) ∈ weightedNormLattice n S
    rw [pullback_translate]
    exact weightedNormLattice_translate n S a _ htr

theorem exact_weighted_periodic_intersection {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : A →+ B) (hq : Function.Surjective q)
    (H : ι → AddSubgroup A) (H' : κ → AddSubgroup B)
    (n l : ℕ) (S : Set (AddSubgroup A)) (S' : Set (AddSubgroup B))
    (hP : directionSum H ≤ weightedNormLattice n S)
    (hP' : directionSum H' ≤ weightedNormLattice l S')
    (hinter : directionSum H ⊓ periodicFunctions q =
      (directionSum H').map (periodicPullback q))
    (hupper : ∀ K ∈ S, weightedNorm n K ∈ directionSum H ∨
      ∃ r ∈ weightedNormLattice l S',
        normCorrection n H K = periodicPullback q r)
    (hlower : ∀ K' ∈ S', ∃ K ∈ S, ∃ v ∈ directionSum H',
      normCorrection n H K = periodicPullback q (weightedNorm l K' - v)) :
    weightedNormLattice n S ⊓ periodicFunctions q =
      (weightedNormLattice l S').map (periodicPullback q) := by
  have hper : (weightedNormLattice l S').map (periodicPullback q) ≤ periodicFunctions q := by
    intro f hf
    obtain ⟨g,_,rfl⟩ := hf
    rw [← pullback_range q hq]
    exact ⟨g,rfl⟩
  rw [exact_norm_lattice_decomposition q hq H H' n l S S' hP hinter hupper hlower]
  ext f
  constructor
  · intro hf
    obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp hf.1
    have hxper : x ∈ periodicFunctions q := by
      simpa using (periodicFunctions q).sub_mem hf.2 (hper hy)
    have hxp : x ∈ directionSum H ⊓ periodicFunctions q := ⟨hx,hxper⟩
    rw [hinter] at hxp
    exact ((weightedNormLattice l S').map (periodicPullback q)).add_mem
      (AddSubgroup.map_mono hP' hxp) hy
  · intro hf
    exact ⟨(show (weightedNormLattice l S').map (periodicPullback q) ≤
      directionSum H ⊔ (weightedNormLattice l S').map (periodicPullback q) from le_sup_right) hf,
      hper hf⟩

#print axioms exact_weighted_periodic_intersection

end BurnsideRankTwo
