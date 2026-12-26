module

public import BurnsideRankTwo.GraphSaturation

@[expose] public section

namespace BurnsideRankTwo

variable {R : Type} [CommRing R]

def rootPowerSpan (z : R) : AddSubgroup R :=
  AddSubgroup.closure (Set.range fun k : ℕ => z^k)

theorem rootPowerSpan_mul (z : R) (x y : R)
    (hx : x ∈ rootPowerSpan z) (hy : y ∈ rootPowerSpan z) :
    x*y ∈ rootPowerSpan z := by
  apply AddSubgroup.closure_induction₂ (k := Set.range fun k : ℕ => z^k) 
    (p := fun a b _ _ => a*b ∈ rootPowerSpan z) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · rintro a b ⟨i,rfl⟩ ⟨j,rfl⟩
    exact AddSubgroup.subset_closure ⟨i+j,pow_add _ _ _⟩
  · intros
    rw [zero_mul]
    exact (rootPowerSpan z).zero_mem
  · intros
    rw [mul_zero]
    exact (rootPowerSpan z).zero_mem
  · intro a b c ha hb hc hac hbc
    rw [add_mul]
    exact (rootPowerSpan z).add_mem hac hbc
  · intro b c a hb hc ha hab hac
    rw [mul_add]
    exact (rootPowerSpan z).add_mem hab hac
  · intro a b _ _ h
    rw [neg_mul]
    exact (rootPowerSpan z).neg_mem h
  · intro a b _ _ h
    rw [mul_neg]
    exact (rootPowerSpan z).neg_mem h

def rootPowerSubalgebra (z : R) : Subalgebra ℤ R where
  carrier := rootPowerSpan z
  zero_mem' := (rootPowerSpan z).zero_mem
  one_mem' := AddSubgroup.subset_closure ⟨0,pow_zero z⟩
  add_mem' := (rootPowerSpan z).add_mem
  mul_mem' := fun hx hy => rootPowerSpan_mul z _ _ hx hy
  algebraMap_mem' := by
    intro k
    have h : (1 : R) ∈ rootPowerSpan z := AddSubgroup.subset_closure ⟨0,pow_zero z⟩
    simpa using (rootPowerSpan z).zsmul_mem h k

theorem rootPowerSubalgebra_eq_adjoin (z : R) :
    rootPowerSubalgebra z = Algebra.adjoin ℤ {z} := by
  apply le_antisymm
  · intro a ha
    change a ∈ AddSubgroup.closure (Set.range fun k : ℕ => z^k) at ha
    have hz : z ∈ Algebra.adjoin ℤ ({z} : Set R) := Algebra.subset_adjoin (by simp)
    exact (show AddSubgroup.closure (Set.range fun k : ℕ => z^k) ≤
      (Algebra.adjoin ℤ {z}).toSubring.toAddSubgroup from by
       rw [AddSubgroup.closure_le]
       rintro _ ⟨k,rfl⟩
       exact (Algebra.adjoin ℤ {z}).pow_mem hz k) ha
  · apply Algebra.adjoin_le
    intro a ha
    have he : a=z := by simpa using ha
    subst a
    exact AddSubgroup.subset_closure ⟨1,pow_one z⟩

abbrev RootIntegerRing (z : R) := Algebra.adjoin ℤ ({z} : Set R)

def integerRoot (z : R) : RootIntegerRing z :=
  ⟨z,Algebra.subset_adjoin (by simp)⟩

theorem integerRoot_span_top (z : R) :
    rootPowerSpan (integerRoot z) = ⊤ := by
  apply top_unique
  intro u _
  let f : RootIntegerRing z →+ R := (Algebra.adjoin ℤ ({z} : Set R)).val.toAddMonoidHom
  have he : (rootPowerSpan (integerRoot z)).map f = rootPowerSpan z := by
    unfold rootPowerSpan
    rw [AddMonoidHom.map_closure]
    congr 1
    ext x
    constructor
    · rintro ⟨v,⟨k,rfl⟩,rfl⟩
      exact ⟨k,rfl⟩
    · rintro ⟨k,rfl⟩
      exact ⟨(integerRoot z)^k,⟨k,rfl⟩,rfl⟩
  have hu : f u ∈ rootPowerSpan z := by
    change (u : R) ∈ rootPowerSubalgebra z
    rw [rootPowerSubalgebra_eq_adjoin]
    exact u.property
  rw [← he] at hu
  obtain ⟨v,hv,hev⟩ := hu
  exact (Subtype.ext hev : v=u) ▸ hv

theorem integerRoot_primitive {n : ℕ} {z : R} (h : IsPrimitiveRoot z n) :
    IsPrimitiveRoot (integerRoot z) n := by
  constructor
  · exact Subtype.ext h.pow_eq_one
  · intro k hk
    exact h.dvd_of_pow_eq_one k (congrArg Subtype.val hk)

theorem cyclotomic_integer_graph_saturation [IsDomain R] {n : ℕ} [NeZero n] {z : R}
    (hζ : IsPrimitiveRoot z n) (hn : 1<n) [Fintype (Chart n)]
    (F : Chart n → RootIntegerRing z × RootIntegerRing z) :
    F ∈ (analyticRelationLattice n).map (chartProjection (integerRoot_primitive hζ)) ↔
      ∀ i, F i ∈ scaledCharKernel (Binary.P n)
        (chartChar (integerRoot_primitive hζ).pow_eq_one i) n := by
  exact analytic_graph_joint_saturation (integerRoot_primitive hζ) hn
    (integerRoot_span_top z) F

#print axioms cyclotomic_integer_graph_saturation

end BurnsideRankTwo
