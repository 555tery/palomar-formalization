module

public import BurnsideRankTwo.PeriodicNormDescent

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Finite A] [Finite B]

def translateArray (a : A) (f : A → ℤ) : A → ℤ := fun x => f (x+a)

@[simp] theorem translateArray_zero (f : A → ℤ) : translateArray 0 f = f := by
  funext a
  simp [translateArray]

theorem translate_invariant (H : AddSubgroup A) (f : A → ℤ)
    (hf : InvariantUnder H f) (a : A) : InvariantUnder H (translateArray a f) := by
  intro x t ht
  change f ((x+t)+a) = f (x+a)
  simpa only [add_assoc,add_comm t a] using hf (x+a) t ht

noncomputable def weightedNormLattice (n : ℕ) (S : Set (AddSubgroup A)) :
    AddSubgroup (A → ℤ) :=
  AddSubgroup.closure {f | ∃ K ∈ S, ∃ a : A, f = translateArray a (weightedNorm n K)}

theorem weightedNormLattice_gen (n : ℕ) (S : Set (AddSubgroup A))
    (K : AddSubgroup A) (hK : K ∈ S) (a : A) :
    translateArray a (weightedNorm n K) ∈ weightedNormLattice n S :=
  AddSubgroup.subset_closure ⟨K,hK,a,rfl⟩

theorem weightedNormLattice_translate (n : ℕ) (S : Set (AddSubgroup A))
    (a : A) (f : A → ℤ) (hf : f ∈ weightedNormLattice n S) :
    translateArray a f ∈ weightedNormLattice n S := by
  refine AddSubgroup.closure_induction (fun x hx => ?_) ?_ ?_ ?_ hf
  · obtain ⟨K,hK,b,rfl⟩ := hx
    have he : translateArray a (translateArray b (weightedNorm n K)) =
      translateArray (a+b) (weightedNorm n K) := by funext x; simp [translateArray,add_assoc]
    rw [he]
    exact weightedNormLattice_gen n S K hK _
  · exact (weightedNormLattice n S).zero_mem
  · intro x y _ _ hx hy
    exact (weightedNormLattice n S).add_mem hx hy
  · intro x _ hx
    exact (weightedNormLattice n S).neg_mem hx

theorem directionSum_translate {ι : Type*} [Fintype ι] (H : ι → AddSubgroup A)
    (a : A) (f : A → ℤ) (hf : f ∈ directionSum H) :
    translateArray a f ∈ directionSum H := by
  obtain ⟨v,hv,rfl⟩ := hf
  refine ⟨fun i => translateArray a (v i),fun i => translate_invariant _ _ (hv i) a,?_⟩
  funext x
  simp [translateArray,Finset.sum_apply]

theorem cosetNorm_as_translate (K : AddSubgroup A) (a : A) :
    cosetNorm K (QuotientAddGroup.mk' K a) = translateArray (-a) (subgroupIndicator K) := by
  classical
  funext x
  have hk : x + -a ∈ K ↔ QuotientAddGroup.mk' K (x + -a) = 0 := by
    change x + -a ∈ K ↔ x + -a ∈ (QuotientAddGroup.mk' K).ker
    rw [QuotientAddGroup.ker_mk' K]
  have he : QuotientAddGroup.mk' K x = QuotientAddGroup.mk' K a ↔ x + -a ∈ K := by
    rw [hk,map_add,map_neg,← sub_eq_add_neg,sub_eq_zero]
  simp only [cosetNorm,fiberIndicator,subgroupIndicator,translateArray,he]

theorem primitiveLattice_le_weightedNormLattice {ι : Type*} [Fintype ι]
    (H : ι → AddSubgroup A) (n : ℕ) (S : Set (AddSubgroup A))
    (hH : ∀ i, H i ∈ S) (hc : ∀ i, Nat.card (H i) = n) (hn : n ≠ 0) :
    directionSum H ≤ weightedNormLattice n S := by
  rw [← primitiveCosetLattice_eq,primitiveCosetLattice,AddSubgroup.closure_le]
  rintro f ⟨i,b,rfl⟩
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (H i) b
  rw [cosetNorm_as_translate]
  have hw : weightedNorm n (H i) = subgroupIndicator (H i) := by
    simp [weightedNorm,hc,hn]
  rw [← hw]
  exact weightedNormLattice_gen n S _ (hH i) _

theorem selectedPrimitive_sum_mem {ι : Type*} [Fintype ι] (H : ι → AddSubgroup A)
    (K : AddSubgroup A) : (∑ i : ι, selectedPrimitive H K i) ∈ directionSum H :=
  ⟨selectedPrimitive H K, selectedPrimitive_invariant H K,rfl⟩

theorem lowerSelected_sum_mem {ι : Type*} [Fintype ι] (H : ι → AddSubgroup B)
    (S : ι → Prop) : (∑ i : ι, lowerSelected H S i) ∈ directionSum H := by
  classical
  refine ⟨lowerSelected H S,?_,rfl⟩
  intro i
  by_cases hi : S i
  · simpa [lowerSelected,hi] using subgroupIndicator_invariant (H i)
  · simp only [lowerSelected,hi,if_false]
    intro a t ht
    rfl

theorem pullback_translate (q : A →+ B) (a : A) (f : B → ℤ) :
    periodicPullback q (translateArray (q a) f) =
      translateArray a (periodicPullback q f) := by
  funext x
  change f (q x + q a) = f (q (x+a))
  rw [map_add]

end BurnsideRankTwo
