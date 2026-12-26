module

public import BurnsideRankTwo.RankTwoNormGeometry
public import BurnsideRankTwo.ReductionFibers
public import BurnsideRankTwo.RankTwoNormCorrection

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

def reductionNormDirection (p k : ℕ) (hp : p.Prime) :
    Direction p (k+1) → Direction p k :=
  Sum.map (reduceRing p (k+1)) (reduceNonunit p k hp)

theorem reductionNormDirection_map (p k : ℕ) (hp : p.Prime)
    (i : Direction p (k+1)) :
    (directionLine i).map (reducePlane p (k+1)) =
      directionLine (reductionNormDirection p k hp i) := by
  rcases i with c | c
  · exact reduce_slope p (k+1) c
  · exact reduce_vertical p (k+1) c.val

theorem reductionNormDirection_fiber (p k : ℕ) (hp : p.Prime) (j : Direction p k) :
    Nat.card {i // reductionNormDirection p k hp i = j} = p := by
  rcases j with b | b
  · let e : {i // reductionNormDirection p k hp i = Sum.inl b} ≃
        {a : ZMod (p^(k+2)) // reduceRing p (k+1) a = b} :=
      { toFun := by
          rintro ⟨i,hi⟩
          rcases i with c | c
          · exact ⟨c,Sum.inl.inj hi⟩
          · cases hi
        invFun := fun a => ⟨Sum.inl a.val,congrArg Sum.inl a.property⟩
        left_inv := by
          rintro ⟨i,hi⟩
          rcases i with c | c
          · rfl
          · cases hi
        right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans (reduction_fiber_card p (k+1) hp b)
  · let e : {i // reductionNormDirection p k hp i = Sum.inr b} ≃
        {c // reduceNonunit p k hp c = b} :=
      { toFun := by
          rintro ⟨i,hi⟩
          rcases i with c | c
          · cases hi
          · exact ⟨c,Sum.inr.inj hi⟩
        invFun := fun a => ⟨Sum.inr a.val,congrArg Sum.inr a.property⟩
        left_inv := by
          rintro ⟨i,hi⟩
          rcases i with c | c
          · cases hi
          · rfl
        right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans (reduction_nonunit_fiber_card p k hp b)

theorem planeReduction_kernel_card (p k : ℕ) (hp : p.Prime) :
    Nat.card (reducePlane p k).ker = p*p := by
  letI : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  letI : NeZero (p^(k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have he := AddSubgroup.card_ker_mul_card_of_surjective (f := reducePlane p k) (reducePlane_surjective p k)
  rw [Nat.card_prod,Nat.card_prod,Nat.card_eq_fintype_card (α := ZMod (p^k)),ZMod.card,
    Nat.card_eq_fintype_card (α := ZMod (p^(k+1))),ZMod.card] at he
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hp.pos _))
  calc
    Nat.card (reducePlane p k).ker * (p^k*p^k) = p^(k+1)*p^(k+1) := he
    _ = (p*p)*(p^k*p^k) := by rw [pow_succ]; ring

theorem normDirection_card (p k : ℕ) (hp : p.Prime) (i : Direction p k) :
    Nat.card (directionLine i) = p^(k+1) := by
  letI : NeZero (p^(k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rcases i with c | c
  · change Nat.card (slopeLine c) = _
    let e : slopeLine c ≃ ZMod (p^(k+1)) :=
      { toFun := fun x => x.val.1
        invFun := fun a => ⟨(a,c*a),(mem_slope c _).2 rfl⟩
        left_inv := fun x => Subtype.ext (Prod.ext rfl ((mem_slope c x.val).1 x.property).symm)
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e,Nat.card_eq_fintype_card,ZMod.card]
  · change Nat.card (verticalLine c.val) = _
    let e : verticalLine c.val ≃ ZMod (p^(k+1)) :=
      { toFun := fun x => x.val.2
        invFun := fun a => ⟨(c.val*a,a),(mem_vertical c.val _).2 rfl⟩
        left_inv := fun x => Subtype.ext (Prod.ext ((mem_vertical c.val x.val).1 x.property).symm rfl)
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e,Nat.card_eq_fintype_card,ZMod.card]

theorem normDirection_kernel_card (p k : ℕ) (hp : p.Prime)
    (i : Direction p (k+1)) :
    Nat.card (directionLine i ⊓ (reducePlane p (k+1)).ker :
      AddSubgroup (NormPlane p (k+2))) = p := by
  letI : NeZero (p^(k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  letI : NeZero (p^(k+2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  apply primitive_direction_kernel_card (reducePlane p (k+1)) (directionLine i) p (p^(k+1))
    (pow_pos hp.pos _)
  · rw [normDirection_card p (k+1) hp i,pow_succ,mul_comm]
  · rw [reductionNormDirection_map p k hp i,normDirection_card p k hp]

theorem inflated_selection_const (p k : ℕ) (hp : p.Prime)
    (v : NormPlane p (k+1)) (i : Direction p (k+1)) :
    AddSubgroup.zmultiples (inflateNormPlane p (k+1) hp v) ≤ directionLine i ↔
      AddSubgroup.zmultiples v ≤ directionLine (reductionNormDirection p k hp i) := by
  rw [← reductionNormDirection_map]
  exact inflate_cyclic_le_direction_iff p (k+1) hp i v

theorem rank_two_inflated_norm_correction_descends (p k : ℕ) (hp : p.Prime)
    [NeZero (p^(k+1))] [NeZero (p^(k+2))]
    [Fintype (Direction p k)] [Fintype (Direction p (k+1))]
    (v : NormPlane p (k+1))
    (hperiodic : InvariantUnder (reducePlane p (k+1)).ker
      (normCorrection (p^(k+2)) directionLine
        (AddSubgroup.zmultiples (inflateNormPlane p (k+1) hp v)))) :
    normCorrection (p^(k+2)) directionLine
        (AddSubgroup.zmultiples (inflateNormPlane p (k+1) hp v)) =
      periodicPullback (reducePlane p (k+1))
        (weightedNorm (p^k) (AddSubgroup.zmultiples
          (inflateNormPlane p k hp (reducePlane p k v))) -
          ∑ j : Direction p k, selectedPrimitive directionLine (AddSubgroup.zmultiples v) j) := by
  classical
  let K := AddSubgroup.zmultiples (inflateNormPlane p (k+1) hp v)
  have he : p*p*p^k = p^(k+2) := by rw [show k+2=k+1+1 by omega,pow_succ,pow_succ]; ring
  have hdiv : Nat.card K ∣ p*p*p^k := by
    rw [he]
    exact cyclic_pair_divides_exponent _ _
  have hdiv' : Nat.card (K.map (reducePlane p (k+1))) ∣ p^k := by
    rw [show K.map (reducePlane p (k+1)) = AddSubgroup.zmultiples
        (inflateNormPlane p k hp (reducePlane p k v)) from cyclic_inflated_map p k hp v]
    exact inflated_cyclic_card_divides_exponent p k hp _
  have hper : InvariantUnder (reducePlane p (k+1)).ker
      (normCorrection (p*p*p^k) directionLine K) := by rw [he]; exact hperiodic
  funext a
  have hh := periodic_weighted_correction_descends (reducePlane p (k+1)) directionLine directionLine
    (reductionNormDirection p k hp) K (fun j => AddSubgroup.zmultiples v ≤ directionLine j)
    p (p^k) hp.ne_zero (planeReduction_kernel_card p (k+1) hp) hdiv hdiv'
    (reductionNormDirection_map p k hp) (normDirection_kernel_card p k hp)
    (inflated_selection_const p k hp v) (reductionNormDirection_fiber p k hp) hper a
  rw [he,show K.map (reducePlane p (k+1)) = AddSubgroup.zmultiples
        (inflateNormPlane p k hp (reducePlane p k v)) from cyclic_inflated_map p k hp v] at hh
  change normCorrection (p^(k+2)) directionLine K a =
    (weightedNorm (p^k) (AddSubgroup.zmultiples
          (inflateNormPlane p k hp (reducePlane p k v))) -
      ∑ j : Direction p k, selectedPrimitive directionLine (AddSubgroup.zmultiples v) j)
        (reducePlane p (k+1) a)
  simpa only [Pi.sub_apply,Finset.sum_apply,lowerSelected,selectedPrimitive] using hh

#print axioms rank_two_inflated_norm_correction_descends

end BurnsideRankTwo
