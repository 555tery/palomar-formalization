module

public import BurnsideRankTwo.NormCorrection

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Finite A] [Finite B]

theorem card_inter_ker_mul_card_map (q : A →+ B) (K : AddSubgroup A) :
    Nat.card (K ⊓ q.ker : AddSubgroup A) * Nat.card (K.map q) = Nat.card K := by
  let f : K →+ (K.map q) :=
    { toFun := fun x => ⟨q x.val, ⟨x.val,x.property,rfl⟩⟩
      map_zero' := Subtype.ext (map_zero q)
      map_add' := fun x y => Subtype.ext (map_add q x.val y.val) }
  have hf : Function.Surjective f := by
    intro b
    obtain ⟨a, ha, he⟩ := b.property
    exact ⟨⟨a,ha⟩, Subtype.ext he⟩
  let e : (K ⊓ q.ker : AddSubgroup A) ≃ f.ker :=
    { toFun := fun x => ⟨⟨x.val,x.property.1⟩, Subtype.ext x.property.2⟩
      invFun := fun x => ⟨x.val.val,x.val.property,congrArg Subtype.val x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  exact AddSubgroup.card_ker_mul_card_of_surjective hf

theorem mem_sup_ker_iff_map (q : A →+ B) (K : AddSubgroup A) (a : A) :
    a ∈ K ⊔ q.ker ↔ q a ∈ K.map q := by
  constructor
  · intro h
    obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp h
    exact ⟨x,hx,by rw [map_add,show q y = 0 from hy,add_zero]⟩
  · rintro ⟨x,hx,he⟩
    exact AddSubgroup.mem_sup.mpr ⟨x,hx,a-x,by change q (a-x) = 0; rw [map_sub,he,sub_self],by abel⟩

theorem indicator_sup_ker (q : A →+ B) (K : AddSubgroup A) (a : A) :
    subgroupIndicator (K ⊔ q.ker) a = subgroupIndicator (K.map q) (q a) := by
  classical
  simp only [subgroupIndicator,mem_sup_ker_iff_map]

theorem quotient_average_indicator (q : A →+ B) (K : AddSubgroup A) (a : A) :
    subgroupAverage q.ker (subgroupIndicator K) a =
      (Nat.card (K ⊓ q.ker : AddSubgroup A) : ℤ) * subgroupIndicator (K.map q) (q a) := by
  rw [indicator_average, indicator_sup_ker]

theorem weighted_coefficient_descends (q : A →+ B) (K : AddSubgroup A) (p m : ℕ)
    (hdiv : Nat.card K ∣ p*m) (hdiv' : Nat.card (K.map q) ∣ m) :
    (p*m / Nat.card K) * Nat.card (K ⊓ q.ker : AddSubgroup A) =
      p * (m / Nat.card (K.map q)) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := K.map q))
  calc
    (p*m / Nat.card K) * Nat.card (K ⊓ q.ker : AddSubgroup A) * Nat.card (K.map q) =
      (p*m / Nat.card K) * Nat.card K := by
        rw [mul_assoc, card_inter_ker_mul_card_map]
    _ = p*m := Nat.div_mul_cancel hdiv
    _ = p * (m / Nat.card (K.map q)) * Nat.card (K.map q) := by
      rw [mul_assoc, Nat.div_mul_cancel hdiv']

theorem quotient_average_weighted_norm (q : A →+ B) (K : AddSubgroup A)
    (p m : ℕ) (hdiv : Nat.card K ∣ p*m) (hdiv' : Nat.card (K.map q) ∣ m)
    (a : A) :
    subgroupAverage q.ker (weightedNorm (p*m) K) a =
      (p : ℤ) * weightedNorm m (K.map q) (q a) := by
  rw [weightedNorm_average, indicator_sup_ker]
  have hc := congrArg (fun z : ℕ => (z : ℤ)) (weighted_coefficient_descends q K p m hdiv hdiv')
  simp only [Nat.cast_mul] at hc
  rw [hc]
  simp [weightedNorm, Pi.smul_apply, zsmul_eq_mul, mul_assoc]

#print axioms quotient_average_weighted_norm

end BurnsideRankTwo
