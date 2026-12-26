module

public import BurnsideRankTwo.CosetTransfer

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable {A B ι : Type*} [AddCommGroup A] [AddCommGroup B]
  [Finite A] [Finite B] [Fintype ι]

def directionSum (H : ι → AddSubgroup A) : AddSubgroup (A → ℤ) where
  carrier := {g | ∃ f : ι → A → ℤ, (∀ i, InvariantUnder (H i) (f i)) ∧
    g = ∑ i : ι, f i}
  zero_mem' := by
    refine ⟨fun _ => 0, ?_, by simp⟩
    intro i a t ht
    rfl
  add_mem' := by
    rintro g h ⟨f, hf, rfl⟩ ⟨v, hv, rfl⟩
    refine ⟨fun i => f i + v i, ?_, ?_⟩
    · intro i a t ht
      change f i (a+t) + v i (a+t) = f i a + v i a
      rw [hf i a t ht, hv i a t ht]
    · rw [Finset.sum_add_distrib]
  neg_mem' := by
    rintro g ⟨f, hf, rfl⟩
    refine ⟨fun i => -f i, ?_, ?_⟩
    · intro i a t ht
      change -f i (a+t) = -f i a
      rw [hf i a t ht]
    · rw [Finset.sum_neg_distrib]

theorem single_direction_mem (H : ι → AddSubgroup A) (i : ι) (f : A → ℤ)
    (hf : InvariantUnder (H i) f) : f ∈ directionSum H := by
  classical
  refine ⟨fun j => if j = i then f else 0, ?_, ?_⟩
  · intro j
    by_cases h : j = i
    · subst j
      simpa using hf
    · simp only [h, if_false]
      intro a t ht
      rfl
  · simp

theorem directionSum_eq_span (H : ι → AddSubgroup A) :
    directionSum H =
      AddSubgroup.closure {f | ∃ i, InvariantUnder (H i) f} := by
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩
    apply AddSubgroup.sum_mem
    intro i _
    exact AddSubgroup.subset_closure ⟨i, hf i⟩
  · rw [AddSubgroup.closure_le]
    rintro f ⟨i, hf⟩
    exact single_direction_mem H i f hf

theorem directionSum_congr_range {κ : Type*} [Fintype κ]
    (H : ι → AddSubgroup A) (K : κ → AddSubgroup A)
    (he : Set.range H = Set.range K) :
    directionSum H = directionSum K := by
  rw [directionSum_eq_span, directionSum_eq_span]
  congr 1
  ext f
  constructor
  · rintro ⟨i, hi⟩
    have hmem : H i ∈ Set.range K := he ▸ Set.mem_range_self i
    obtain ⟨j, hj⟩ := hmem
    exact ⟨j, hj.symm ▸ hi⟩
  · rintro ⟨j, hj⟩
    have hmem : K j ∈ Set.range H := he.symm ▸ Set.mem_range_self j
    obtain ⟨i, hi⟩ := hmem
    exact ⟨i, hi.symm ▸ hj⟩

theorem primitive_span_intersection (q : A →+ B) (hq : Function.Surjective q)
    (H : ι → AddSubgroup A)
    (hcross : ∀ i j, i ≠ j → q.ker ≤ H i ⊔ H j) :
    directionSum H ⊓ periodicFunctions q =
      (directionSum (fun i => (H i).map q)).map (periodicPullback q) := by
  ext f
  constructor
  · intro hf
    obtain ⟨v,hv,rfl⟩ := hf.1
    obtain ⟨g,hg,_,he⟩ := periodic_sum_descends q hq H hcross v hv hf.2
    exact ⟨∑ i : ι, g i, ⟨g,hg,rfl⟩, he⟩
  · rintro ⟨g, ⟨v,hv,rfl⟩,rfl⟩
    refine ⟨?_, ?_⟩
    · refine ⟨fun i => periodicPullback q (v i), ?_, ?_⟩
      · intro i
        exact (invariant_pullback_iff q hq (H i) (v i)).2 (hv i)
      · rw [map_sum]
    · rw [← pullback_range q hq]
      exact ⟨∑ i : ι, v i,rfl⟩

end BurnsideRankTwo
