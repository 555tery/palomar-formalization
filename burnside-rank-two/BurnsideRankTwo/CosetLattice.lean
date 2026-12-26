module

public import BurnsideRankTwo.PrimitiveSpan

@[expose] public section

namespace BurnsideRankTwo

variable {A ι : Type*} [AddCommGroup A] [Finite A] [Fintype ι]

noncomputable def cosetNorm (H : AddSubgroup A) (b : A ⧸ H) : A → ℤ :=
  fiberIndicator (QuotientAddGroup.mk' H) b

theorem periodic_quotient_iff (H : AddSubgroup A) (f : A → ℤ) :
    f ∈ periodicFunctions (QuotientAddGroup.mk' H) ↔ InvariantUnder H f := by
  have he : (QuotientAddGroup.mk' H).ker = H := QuotientAddGroup.ker_mk' H
  constructor
  · intro hf a t ht
    exact hf a t (show t ∈ (QuotientAddGroup.mk' H).ker from he.symm ▸ ht)
  · intro hf a t ht
    exact hf a t (show t ∈ H from he ▸ (show t ∈ (QuotientAddGroup.mk' H).ker from ht))

theorem cosetNorm_span (H : AddSubgroup A) :
    AddSubgroup.closure (Set.range (cosetNorm H)) =
      periodicFunctions (QuotientAddGroup.mk' H) := by
  classical
  letI : Fintype (A ⧸ H) := Fintype.ofFinite _
  exact fiberIndicators_span (QuotientAddGroup.mk' H) (QuotientAddGroup.mk'_surjective H)

noncomputable def primitiveCosetLattice (H : ι → AddSubgroup A) :
    AddSubgroup (A → ℤ) :=
  AddSubgroup.closure {f | ∃ i : ι, ∃ b : A ⧸ H i, f = cosetNorm (H i) b}

theorem primitiveCosetLattice_eq (H : ι → AddSubgroup A) :
    primitiveCosetLattice H = directionSum H := by
  apply le_antisymm
  · rw [primitiveCosetLattice, AddSubgroup.closure_le]
    rintro _ ⟨i,b,rfl⟩
    apply single_direction_mem H i
    apply (periodic_quotient_iff (H i) _).1
    exact indicator_mem_periodic _ _
  · rw [directionSum_eq_span, AddSubgroup.closure_le]
    rintro f ⟨i,hf⟩
    have hm := (periodic_quotient_iff (H i) f).2 hf
    rw [← cosetNorm_span] at hm
    apply (show AddSubgroup.closure (Set.range (cosetNorm (H i))) ≤ primitiveCosetLattice H from ?_) hm
    rw [AddSubgroup.closure_le]
    rintro _ ⟨b,rfl⟩
    exact AddSubgroup.subset_closure ⟨i,b,rfl⟩

end BurnsideRankTwo
