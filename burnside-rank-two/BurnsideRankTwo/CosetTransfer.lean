module

public import BurnsideRankTwo.PeriodicTransfer
public import BurnsideRankTwo.AveragingTransfer

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

noncomputable def fiberIndicator (q : A →+ B) (b : B) (a : A) : ℤ := by
  classical
  exact if q a = b then 1 else 0

theorem indicator_mem_periodic (q : A →+ B) (b : B) :
    fiberIndicator q b ∈ periodicFunctions q := by
  classical
  intro a t ht
  simp [fiberIndicator, map_add, ht]

theorem fiberIndicators_span (q : A →+ B) (hq : Function.Surjective q)
    [Fintype B] :
    AddSubgroup.closure (Set.range (fiberIndicator q)) = periodicFunctions q := by
  classical
  apply le_antisymm
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨b, rfl⟩
    exact indicator_mem_periodic q b
  · intro f hf
    rw [← pullback_range q hq] at hf
    obtain ⟨g, rfl⟩ := hf
    have he : periodicPullback q g = ∑ b : B, g b • fiberIndicator q b := by
      funext a
      rw [Finset.sum_apply]
      change g (q a) = ∑ b : B, g b • fiberIndicator q b a
      rw [Finset.sum_eq_single (q a)]
      · simp [fiberIndicator]
      · intro b _ hb
        simp [fiberIndicator, Ne.symm hb]
      · simp
    rw [he]
    apply AddSubgroup.sum_mem
    intro b _
    have hm : fiberIndicator q b ∈ AddSubgroup.closure (Set.range (fiberIndicator q)) :=
      AddSubgroup.subset_closure ⟨b, rfl⟩
    exact (AddSubgroup.closure (Set.range (fiberIndicator q))).zsmul_mem hm (g b)

theorem invariant_pullback_iff [Finite A] [Finite B]
    (q : A →+ B) (hq : Function.Surjective q) (H : AddSubgroup A) (g : B → ℤ) :
    InvariantUnder H (periodicPullback q g) ↔ InvariantUnder (H.map q) g := by
  constructor
  · intro h b t ht
    obtain ⟨u, hu, rfl⟩ := ht
    obtain ⟨a, rfl⟩ := hq b
    have he := h a u hu
    simpa [periodicPullback, map_add] using he
  · intro h a t ht
    have he := h (q a) (q t) ⟨t, ht, rfl⟩
    simpa [periodicPullback, map_add] using he

theorem periodic_sum_descends [Finite A] [Finite B] {ι : Type*} [Fintype ι]
    (q : A →+ B) (hq : Function.Surjective q)
    (H : ι → AddSubgroup A)
    (hcross : ∀ i j, i ≠ j → q.ker ≤ H i ⊔ H j)
    (f : ι → A → ℤ) (hf : ∀ i, InvariantUnder (H i) (f i))
    (hsum : ∑ i : ι, f i ∈ periodicFunctions q) :
    ∃ g : ι → B → ℤ, (∀ i, InvariantUnder ((H i).map q) (g i)) ∧
      (∀ i, periodicPullback q (g i) = f i) ∧
      periodicPullback q (∑ i : ι, g i) = ∑ i : ι, f i := by
  classical
  have hL : InvariantUnder q.ker (∑ i : ι, f i) := by
    intro a t ht
    exact hsum a t ht
  have hper : ∀ i, f i ∈ periodicFunctions q := by
    intro i a t ht
    exact separate_periodic_components q.ker H f hf hcross hL i a t ht
  have hex : ∀ i, ∃ g : B → ℤ, periodicPullback q g = f i := by
    intro i
    have h := hper i
    rw [← pullback_range q hq] at h
    exact h
  choose g hg using hex
  refine ⟨g, ?_, hg, ?_⟩
  · intro i
    apply (invariant_pullback_iff q hq (H i) (g i)).1
    rw [hg]
    exact hf i
  · rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => hg i

end BurnsideRankTwo
