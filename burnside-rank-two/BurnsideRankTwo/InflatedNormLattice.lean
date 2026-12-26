module

public import BurnsideRankTwo.RankTwoPeriodicNormDescent

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable {A : Type*} [AddCommGroup A] [Finite A]

theorem invariant_mem_weightedNormLattice (n : ℕ) (S : Set (AddSubgroup A))
    (K : AddSubgroup A) (hK : K ∈ S) (hc : Nat.card K = n) (hn : n ≠ 0)
    (f : A → ℤ) (hf : InvariantUnder K f) :
    f ∈ weightedNormLattice n S := by
  have hm := (periodic_quotient_iff K f).2 hf
  rw [← cosetNorm_span K] at hm
  apply (show AddSubgroup.closure (Set.range (cosetNorm K)) ≤ weightedNormLattice n S from ?_) hm
  rw [AddSubgroup.closure_le]
  rintro _ ⟨b,rfl⟩
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective K b
  rw [cosetNorm_as_translate]
  have hw : weightedNorm n K = subgroupIndicator K := by simp [weightedNorm,hc,hn]
  rw [← hw]
  exact weightedNormLattice_gen n S K hK _

def cyclicNormFamily (A : Type*) [AddCommGroup A] : Set (AddSubgroup A) :=
  Set.range AddSubgroup.zmultiples

def inflatedCyclicFamily (p k : ℕ) (hp : p.Prime) :
    Set (AddSubgroup (NormPlane p (k+1))) :=
  Set.range fun v : NormPlane p k => AddSubgroup.zmultiples (inflateNormPlane p k hp v)

theorem slope_card_zmod {n : ℕ} [NeZero n] (c : ZMod n) :
    Nat.card (slopeLine c) = n := by
  let e : slopeLine c ≃ ZMod n :=
    { toFun := fun x => x.val.1
      invFun := fun a => ⟨(a,c*a),(mem_slope c _).2 rfl⟩
      left_inv := fun x => Subtype.ext (Prod.ext rfl ((mem_slope c x.val).1 x.property).symm)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,ZMod.card]

theorem vertical_card_zmod {n : ℕ} [NeZero n] (c : ZMod n) :
    Nat.card (verticalLine c) = n := by
  let e : verticalLine c ≃ ZMod n :=
    { toFun := fun x => x.val.2
      invFun := fun a => ⟨(c*a,a),(mem_vertical c _).2 rfl⟩
      left_inv := fun x => Subtype.ext (Prod.ext ((mem_vertical c x.val).1 x.property).symm rfl)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,ZMod.card]

theorem direction_contains_inflated_cyclic (p k : ℕ) (hp : p.Prime)
    (i : Direction p k) :
    ∃ K ∈ inflatedCyclicFamily p k hp, K ≤ directionLine i ∧ Nat.card K = p^k := by
  letI : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rcases i with c | c
  · let G := slopeLine (reduceRing p k c)
    let K := G.map (inflateNormPlane p k hp)
    refine ⟨K,?_,?_,?_⟩
    · change ∃ v, AddSubgroup.zmultiples (inflateNormPlane p k hp v) = K
      refine ⟨(1,reduceRing p k c),?_⟩
      rw [← AddMonoidHom.map_zmultiples,← slope_eq_zmultiples_pair]
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := ha
      change (inflate p k b.1,inflate p k b.2) ∈ slopeLine c
      exact (inflate_slope_iff p k hp c b.1 b.2).2 hb
    · rw [← Nat.card_congr (G.equivMapOfInjective (inflateNormPlane p k hp)
        (inflateNormPlane_injective p k hp)).toEquiv]
      exact slope_card_zmod _
  · let G := verticalLine (reduceRing p k c.val)
    let K := G.map (inflateNormPlane p k hp)
    refine ⟨K,?_,?_,?_⟩
    · change ∃ v, AddSubgroup.zmultiples (inflateNormPlane p k hp v) = K
      refine ⟨(reduceRing p k c.val,1),?_⟩
      rw [← AddMonoidHom.map_zmultiples,← vertical_eq_zmultiples_pair]
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := ha
      change (inflate p k b.1,inflate p k b.2) ∈ verticalLine c.val
      exact (inflate_vertical_iff p k hp c.val b.1 b.2).2 hb
    · rw [← Nat.card_congr (G.equivMapOfInjective (inflateNormPlane p k hp)
        (inflateNormPlane_injective p k hp)).toEquiv]
      exact vertical_card_zmod _

theorem primitive_le_inflated_lower_norms (p k : ℕ) (hp : p.Prime)
    [NeZero (p^(k+1))] [Fintype (Direction p k)] :
    directionSum (directionLine (R := ZMod (p^(k+1)))) ≤
      weightedNormLattice (p^k) (inflatedCyclicFamily p k hp) := by
  rw [directionSum_eq_span,AddSubgroup.closure_le]
  rintro f ⟨i,hfi⟩
  obtain ⟨K,hK,hle,hcard⟩ := direction_contains_inflated_cyclic p k hp i
  exact invariant_mem_weightedNormLattice (p^k) _ K hK hcard
    (pow_ne_zero _ hp.ne_zero) f (fun a t ht => hfi a t (hle ht))

theorem directionLine_mem_cyclicFamily (p k : ℕ) (hp : p.Prime)
    (i : Direction p k) : directionLine i ∈ cyclicNormFamily (NormPlane p (k+1)) := by
  letI : NeZero (p^(k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rcases i with c | c
  · exact ⟨(1,c),(slope_eq_zmultiples_pair c).symm⟩
  · exact ⟨(c.val,1),(vertical_eq_zmultiples_pair c.val).symm⟩

theorem primitive_le_full_norms (p k : ℕ) (hp : p.Prime)
    [NeZero (p^(k+1))] [Fintype (Direction p k)] :
    directionSum (directionLine (R := ZMod (p^(k+1)))) ≤
      weightedNormLattice (p^(k+1)) (cyclicNormFamily (NormPlane p (k+1))) := by
  rw [directionSum_eq_span,AddSubgroup.closure_le]
  rintro f ⟨i,hfi⟩
  exact invariant_mem_weightedNormLattice (p^(k+1)) _ (directionLine i)
    (directionLine_mem_cyclicFamily p k hp i) (normDirection_card p k hp i)
    (pow_ne_zero _ hp.ne_zero) f hfi

end BurnsideRankTwo
