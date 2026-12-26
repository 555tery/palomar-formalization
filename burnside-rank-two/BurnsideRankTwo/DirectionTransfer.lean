module

public import BurnsideRankTwo.DirectionCharts
public import BurnsideRankTwo.AveragingTransfer

@[expose] public section

namespace BurnsideRankTwo

theorem deepest_multiple (p k : ℕ) (hp : p.Prime) (r : ZMod (p ^ (k+1)))
    (hr : r ≠ 0) :
    ∃ t : ZMod (p ^ (k+1)), t * r = ((p ^ k : ℕ) : ZMod (p ^ (k+1))) := by
  letI : NeZero (p ^ (k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hv : r.val ≠ 0 := mt (ZMod.val_eq_zero r).mp hr
  obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right r.val (p ^ (k+1)))
  have hlt : Nat.gcd r.val (p ^ (k+1)) < p ^ (k+1) :=
    lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hv) (Nat.gcd_dvd_left _ _)) (ZMod.val_lt r)
  have hj' : j ≤ k := by
    by_contra h
    have e : j = k+1 := by omega
    rw [he, e] at hlt
    exact (lt_irrefl _ hlt)
  obtain ⟨u, hu⟩ := pow_dvd_pow p hj'
  refine ⟨(u : ZMod (p ^ (k+1))) * r⁻¹, ?_⟩
  calc
    (u : ZMod (p ^ (k+1))) * r⁻¹ * r = (u : ZMod (p ^ (k+1))) * (r * r⁻¹) := by ring
    _ = _ := by rw [ZMod.mul_inv_eq_gcd, he, ← Nat.cast_mul, mul_comm u, ← hu]

theorem zmod_scale_mem {n : ℕ} [NeZero n] (U : AddSubgroup (ZMod n × ZMod n))
    (v : ZMod n × ZMod n) (hv : v ∈ U) (t : ZMod n) :
    (t * v.1, t * v.2) ∈ U := by
  have h := U.nsmul_mem hv t.val
  convert h using 1
  ext <;> simp [nsmul_eq_mul, ZMod.natCast_zmod_val]

def deepestPlane (p k : ℕ) : AddSubgroup (ZMod (p ^ (k+1)) × ZMod (p ^ (k+1))) :=
  AddSubgroup.closure {(((p ^ k : ℕ) : ZMod (p ^ (k+1))), 0),
                        (0, ((p ^ k : ℕ) : ZMod (p ^ (k+1))))}

theorem deepestPlane_le_of_slope (p k : ℕ) (hp : p.Prime)
    (U : AddSubgroup (ZMod (p ^ (k+1)) × ZMod (p ^ (k+1))))
    (c r s : ZMod (p ^ (k+1))) (hsl : (1,c) ∈ U) (hv : (r,s) ∈ U)
    (hneq : s - r*c ≠ 0) : deepestPlane p k ≤ U := by
  letI : NeZero (p ^ (k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let m : ZMod (p ^ (k+1)) := ((p ^ k : ℕ) : ZMod (p ^ (k+1)))
  have hd : (0, s-r*c) ∈ U := by
    simpa using U.sub_mem hv (zmod_scale_mem U (1,c) hsl r)
  obtain ⟨t, ht⟩ := deepest_multiple p k hp (s-r*c) hneq
  have hY : ((0 : ZMod (p ^ (k+1))), m) ∈ U := by
    simpa [m, ht] using zmod_scale_mem U (0,s-r*c) hd t
  have hX : (m, (0 : ZMod (p ^ (k+1)))) ∈ U := by
    have hx := U.sub_mem (zmod_scale_mem U (1,c) hsl m)
      (zmod_scale_mem U (0,m) hY c)
    simpa [mul_comm] using hx
  rw [deepestPlane, AddSubgroup.closure_le]
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl
  · exact hX
  · exact hY

theorem deepestPlane_le_of_vertical (p k : ℕ) (hp : p.Prime)
    (U : AddSubgroup (ZMod (p ^ (k+1)) × ZMod (p ^ (k+1))))
    (c r s : ZMod (p ^ (k+1))) (hsl : (c,1) ∈ U) (hv : (r,s) ∈ U)
    (hneq : r - s*c ≠ 0) : deepestPlane p k ≤ U := by
  letI : NeZero (p ^ (k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let m : ZMod (p ^ (k+1)) := ((p ^ k : ℕ) : ZMod (p ^ (k+1)))
  have hd : (r-s*c, 0) ∈ U := by
    simpa using U.sub_mem hv (zmod_scale_mem U (c,1) hsl s)
  obtain ⟨t, ht⟩ := deepest_multiple p k hp (r-s*c) hneq
  have hX : (m, (0 : ZMod (p ^ (k+1)))) ∈ U := by
    simpa [m, ht] using zmod_scale_mem U (r-s*c,0) hd t
  have hY : ((0 : ZMod (p ^ (k+1))), m) ∈ U := by
    have hy := U.sub_mem (zmod_scale_mem U (c,1) hsl m)
      (zmod_scale_mem U (m,0) hX c)
    simpa [mul_comm] using hy
  rw [deepestPlane, AddSubgroup.closure_le]
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl
  · exact hX
  · exact hY

theorem deepestPlane_le_two_directions (p k : ℕ) (hp : p.Prime)
    (x y : ZMod (p ^ (k+1)) ⊕ {c : ZMod (p ^ (k+1)) // ¬ IsUnit c})
    (hne : x ≠ y) : deepestPlane p k ≤ directionLine x ⊔ directionLine y := by
  rcases x with a | a <;> rcases y with b | b
  · apply deepestPlane_le_of_slope p k hp _ a 1 b
    · exact (show slopeLine a ≤ slopeLine a ⊔ slopeLine b from le_sup_left) ((mem_slope a _).2 (by simp))
    · exact (show slopeLine b ≤ slopeLine a ⊔ slopeLine b from le_sup_right) ((mem_slope b _).2 (by simp))
    · intro h
      apply hne
      congr
      simpa using (sub_eq_zero.mp h).symm
  · apply deepestPlane_le_of_slope p k hp _ a b.val 1
    · exact (show slopeLine a ≤ slopeLine a ⊔ verticalLine b.val from le_sup_left) ((mem_slope a _).2 (by simp))
    · exact (show verticalLine b.val ≤ slopeLine a ⊔ verticalLine b.val from le_sup_right) ((mem_vertical b.val _).2 (by simp))
    · intro h
      exact b.property (isUnit_iff_exists_inv.2 ⟨a, (sub_eq_zero.mp h).symm⟩)
  · apply deepestPlane_le_of_slope p k hp _ b a.val 1
    · exact (show slopeLine b ≤ verticalLine a.val ⊔ slopeLine b from le_sup_right) ((mem_slope b _).2 (by simp))
    · exact (show verticalLine a.val ≤ verticalLine a.val ⊔ slopeLine b from le_sup_left) ((mem_vertical a.val _).2 (by simp))
    · intro h
      exact a.property (isUnit_iff_exists_inv.2 ⟨b, (sub_eq_zero.mp h).symm⟩)
  · apply deepestPlane_le_of_vertical p k hp _ a.val b.val 1
    · exact (show verticalLine a.val ≤ verticalLine a.val ⊔ verticalLine b.val from le_sup_left) ((mem_vertical a.val _).2 (by simp))
    · exact (show verticalLine b.val ≤ verticalLine a.val ⊔ verticalLine b.val from le_sup_right) ((mem_vertical b.val _).2 (by simp))
    · intro h
      apply hne
      exact congrArg Sum.inr (Subtype.ext (by simpa using (sub_eq_zero.mp h).symm))

abbrev Direction (p k : ℕ) :=
  ZMod (p ^ (k+1)) ⊕ {c : ZMod (p ^ (k+1)) // ¬ IsUnit c}

open scoped BigOperators

theorem primitive_periodic_separation (p k : ℕ) (hp : p.Prime)
    [NeZero (p ^ (k+1))] [Fintype (Direction p k)]
    (f : Direction p k → (ZMod (p ^ (k+1)) × ZMod (p ^ (k+1))) → ℤ)
    (hf : ∀ i, InvariantUnder (directionLine i) (f i))
    (hsum : InvariantUnder (deepestPlane p k) (∑ i : Direction p k, f i))
    (i : Direction p k) :
    InvariantUnder (deepestPlane p k) (f i) := by
  exact separate_periodic_components (deepestPlane p k) directionLine f hf
    (fun i j hij => deepestPlane_le_two_directions p k hp i j hij) hsum i

end BurnsideRankTwo
