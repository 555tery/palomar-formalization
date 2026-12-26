module

public import BurnsideRankTwo.ExactNormTransfer
public import BurnsideRankTwo.Inflation

@[expose] public section

namespace BurnsideRankTwo

abbrev NormPlane (p k : ℕ) := ZMod (p^k) × ZMod (p^k)

def inflateNormPlane (p k : ℕ) (hp : p.Prime) : NormPlane p k →+ NormPlane p (k+1) where
  toFun x := (inflate p k x.1,inflate p k x.2)
  map_zero' := by simp [inflate]
  map_add' x y := Prod.ext (inflate_add p k hp x.1 y.1) (inflate_add p k hp x.2 y.2)

theorem inflateNormPlane_injective (p k : ℕ) (hp : p.Prime) :
    Function.Injective (inflateNormPlane p k hp) := by
  intro x y he
  exact Prod.ext (inflate_injective p k hp (congrArg Prod.fst he))
    (inflate_injective p k hp (congrArg Prod.snd he))

theorem inflate_reduction_scalar (p k : ℕ) (hp : p.Prime) (x : ZMod (p^(k+1))) :
    reduceRing p (k+1) (inflate p (k+1) x) = inflate p k (reduceRing p k x) := by
  letI : NeZero (p^(k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨a,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [inflate_natCast,reduceRing_natCast,reduceRing_natCast,inflate_natCast]

theorem inflate_reduction_plane (p k : ℕ) (hp : p.Prime) (x : NormPlane p (k+1)) :
    reducePlane p (k+1) (inflateNormPlane p (k+1) hp x) =
      inflateNormPlane p k hp (reducePlane p k x) :=
  Prod.ext (inflate_reduction_scalar p k hp x.1) (inflate_reduction_scalar p k hp x.2)

theorem inflate_mem_direction_iff (p k : ℕ) (hp : p.Prime)
    (i : Direction p k) (v : NormPlane p k) :
    inflateNormPlane p k hp v ∈ directionLine i ↔
      v ∈ (directionLine i).map (reducePlane p k) := by
  rcases i with c | c
  · change (inflate p k v.1,inflate p k v.2) ∈ slopeLine c ↔
      v ∈ (slopeLine c).map (reducePlane p k)
    rw [reduce_slope]
    exact inflate_slope_iff p k hp c v.1 v.2
  · change (inflate p k v.1,inflate p k v.2) ∈ verticalLine c.val ↔
      v ∈ (verticalLine c.val).map (reducePlane p k)
    rw [reduce_vertical]
    exact inflate_vertical_iff p k hp c.val v.1 v.2

theorem inflate_cyclic_le_direction_iff (p k : ℕ) (hp : p.Prime)
    (i : Direction p k) (v : NormPlane p k) :
    AddSubgroup.zmultiples (inflateNormPlane p k hp v) ≤ directionLine i ↔
      AddSubgroup.zmultiples v ≤ (directionLine i).map (reducePlane p k) := by
  rw [AddSubgroup.zmultiples_le,AddSubgroup.zmultiples_le,inflate_mem_direction_iff]

theorem zmod_pair_scale_mem_zmultiples {n : ℕ} [NeZero n]
    (v : ZMod n × ZMod n) (r : ZMod n) :
    (r*v.1,r*v.2) ∈ AddSubgroup.zmultiples v := by
  have he : (r*v.1,r*v.2) = r.val • v := by
    apply Prod.ext <;> simp [nsmul_eq_mul,ZMod.natCast_zmod_val]
  rw [he]
  exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples v) _

theorem slope_eq_zmultiples_pair {n : ℕ} [NeZero n] (c : ZMod n) :
    slopeLine c = AddSubgroup.zmultiples (1,c) := by
  apply le_antisymm
  · intro v hv
    have he := (mem_slope c v).1 hv
    have hh := zmod_pair_scale_mem_zmultiples (1,c) v.1
    have hpair : (v.1*1,v.1*c) = v := Prod.ext (mul_one _) (by change v.1*c=v.2; rw [he,mul_comm])
    exact hpair ▸ hh
  · rw [AddSubgroup.zmultiples_le,mem_slope]
    simp

theorem vertical_eq_zmultiples_pair {n : ℕ} [NeZero n] (c : ZMod n) :
    verticalLine c = AddSubgroup.zmultiples (c,1) := by
  apply le_antisymm
  · intro v hv
    have he := (mem_vertical c v).1 hv
    have hh := zmod_pair_scale_mem_zmultiples (c,1) v.2
    have hpair : (v.2*c,v.2*1) = v := Prod.ext (by change v.2*c=v.1; rw [he,mul_comm]) (mul_one _)
    exact hpair ▸ hh
  · rw [AddSubgroup.zmultiples_le,mem_vertical]
    simp

theorem cyclic_pair_of_unit_direction {n : ℕ} [NeZero n] (v : ZMod n × ZMod n)
    (hu : IsUnit v.1 ∨ IsUnit v.2) :
    ∃ i : ZMod n ⊕ {c : ZMod n // ¬ IsUnit c},
      AddSubgroup.zmultiples v = directionLine i := by
  rcases v with ⟨x,y⟩
  change IsUnit x ∨ IsUnit y at hu
  by_cases hx : IsUnit x
  · obtain ⟨u,rfl⟩ := hx
    let c : ZMod n := y * (↑(u⁻¹) : ZMod n)
    refine ⟨Sum.inl c,?_⟩
    change AddSubgroup.zmultiples ((u : ZMod n),y) = slopeLine c
    apply le_antisymm
    · rw [AddSubgroup.zmultiples_le,mem_slope]
      simp [c,mul_assoc]
    · rw [slope_eq_zmultiples_pair,AddSubgroup.zmultiples_le]
      have hh := zmod_pair_scale_mem_zmultiples ((u : ZMod n),y) (↑(u⁻¹) : ZMod n)
      simpa [c,mul_comm] using hh
  · obtain ⟨u,rfl⟩ := hu.resolve_left hx
    let c : ZMod n := x * (↑(u⁻¹) : ZMod n)
    have hc : ¬ IsUnit c := by
      intro hh
      apply hx
      have h := hh.mul u.isUnit
      simpa [c,mul_assoc] using h
    refine ⟨Sum.inr ⟨c,hc⟩,?_⟩
    change AddSubgroup.zmultiples (x,(u : ZMod n)) = verticalLine c
    apply le_antisymm
    · rw [AddSubgroup.zmultiples_le,mem_vertical]
      simp [c,mul_assoc]
    · rw [vertical_eq_zmultiples_pair,AddSubgroup.zmultiples_le]
      have hh := zmod_pair_scale_mem_zmultiples (x,(u : ZMod n)) (↑(u⁻¹) : ZMod n)
      simpa [c,mul_comm] using hh

theorem cyclic_pair_divides_exponent (n : ℕ) (v : ZMod n × ZMod n) :
    Nat.card (AddSubgroup.zmultiples v) ∣ n := by
  rw [Nat.card_zmultiples,addOrderOf_dvd_iff_nsmul_eq_zero]
  apply Prod.ext <;> simp [nsmul_eq_mul]

theorem inflated_cyclic_card_divides_exponent (p k : ℕ) (hp : p.Prime)
    (v : NormPlane p k) :
    Nat.card (AddSubgroup.zmultiples (inflateNormPlane p k hp v)) ∣ p^k := by
  rw [Nat.card_zmultiples,addOrderOf_dvd_iff_nsmul_eq_zero,← map_nsmul]
  have hzero : ((p^k : ℕ) : ZMod (p^k)) = 0 := ZMod.natCast_self _
  have hz : p^k • v = 0 := by
    apply Prod.ext
    · change p^k • v.1 = 0
      rw [nsmul_eq_mul,hzero,zero_mul]
    · change p^k • v.2 = 0
      rw [nsmul_eq_mul,hzero,zero_mul]
  rw [hz,map_zero]

theorem cyclic_pair_primitive_or_inflated (p k : ℕ) (hp : p.Prime)
    (v : NormPlane p (k+1)) :
    (∃ i : Direction p k, AddSubgroup.zmultiples v = directionLine i) ∨
      ∃ w : NormPlane p k, v = inflateNormPlane p k hp w := by
  letI : NeZero (p^(k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  by_cases hu : IsUnit v.1 ∨ IsUnit v.2
  · exact Or.inl (cyclic_pair_of_unit_direction v hu)
  · push_neg at hu
    obtain ⟨x,hx⟩ := inflate_surj_nonunit p k hp v.1 hu.1
    obtain ⟨y,hy⟩ := inflate_surj_nonunit p k hp v.2 hu.2
    exact Or.inr ⟨(x,y),Prod.ext hx.symm hy.symm⟩

theorem cyclic_inflated_map (p k : ℕ) (hp : p.Prime) (v : NormPlane p (k+1)) :
    (AddSubgroup.zmultiples (inflateNormPlane p (k+1) hp v)).map (reducePlane p (k+1)) =
      AddSubgroup.zmultiples (inflateNormPlane p k hp (reducePlane p k v)) := by
  rw [AddMonoidHom.map_zmultiples,inflate_reduction_plane]

end BurnsideRankTwo
