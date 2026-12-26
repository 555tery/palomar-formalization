module

public import BurnsideRankTwo.DirectionTransfer
public import BurnsideRankTwo.PrimitiveSpan

@[expose] public section

namespace BurnsideRankTwo

def reduceRing (p k : ℕ) : ZMod (p ^ (k+1)) →+* ZMod (p^k) :=
  ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) _

def reducePlane (p k : ℕ) :
    (ZMod (p^(k+1)) × ZMod (p^(k+1))) →+
      (ZMod (p^k) × ZMod (p^k)) where
  toFun v := (reduceRing p k v.1, reduceRing p k v.2)
  map_zero' := by simp
  map_add' x y := by simp

theorem reducePlane_surjective (p k : ℕ) :
    Function.Surjective (reducePlane p k) := by
  have hr : Function.Surjective (reduceRing p k) :=
    ZMod.castHom_surjective (pow_dvd_pow p (Nat.le_succ k))
  intro b
  obtain ⟨x,hx⟩ := hr b.1
  obtain ⟨y,hy⟩ := hr b.2
  exact ⟨(x,y), Prod.ext hx hy⟩

theorem reduceRing_natCast (p k a : ℕ) :
    reduceRing p k (a : ZMod (p^(k+1))) = (a : ZMod (p^k)) :=
  map_natCast _ _

theorem reduceRing_power (p k : ℕ) :
    reduceRing p k ((p^k : ℕ) : ZMod (p^(k+1))) = 0 := by
  rw [reduceRing_natCast]
  exact (ZMod.natCast_eq_zero_iff _ _).2 (dvd_refl _)

theorem reduceRing_zero_multiple (p k : ℕ) (hp : p.Prime)
    (x : ZMod (p^(k+1))) (hx : reduceRing p k x = 0) :
    ∃ a : ℕ, x = (a : ZMod (p^(k+1))) * ((p^k : ℕ) : ZMod (p^(k+1))) := by
  letI : NeZero (p^(k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hv : ((x.val : ℕ) : ZMod (p^k)) = 0 := by
    calc
      _ = reduceRing p k (x.val : ZMod (p^(k+1))) := (reduceRing_natCast p k _).symm
      _ = 0 := by rw [ZMod.natCast_zmod_val, hx]
  obtain ⟨a,ha⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hv
  refine ⟨a, ?_⟩
  calc
    x = (x.val : ZMod (p^(k+1))) := (ZMod.natCast_zmod_val x).symm
    _ = _ := by rw [ha, Nat.cast_mul, mul_comm]

theorem deepestPlane_eq_ker (p k : ℕ) (hp : p.Prime) :
    deepestPlane p k = (reducePlane p k).ker := by
  letI : NeZero (p^(k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let m : ZMod (p^(k+1)) := ((p^k : ℕ) : ZMod (p^(k+1)))
  apply le_antisymm
  · rw [deepestPlane, AddSubgroup.closure_le]
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · change (reduceRing p k ((p^k : ℕ) : ZMod (p^(k+1))), reduceRing p k 0) = (0,0)
      exact Prod.ext (reduceRing_power p k) (map_zero _)
    · change (reduceRing p k 0, reduceRing p k ((p^k : ℕ) : ZMod (p^(k+1)))) = (0,0)
      exact Prod.ext (map_zero _) (reduceRing_power p k)
  · intro v hv
    change (reduceRing p k v.1, reduceRing p k v.2) = (0,0) at hv
    obtain ⟨a,ha⟩ := reduceRing_zero_multiple p k hp v.1 (congrArg Prod.fst hv)
    obtain ⟨b,hb⟩ := reduceRing_zero_multiple p k hp v.2 (congrArg Prod.snd hv)
    have hX : (m,0) ∈ deepestPlane p k := AddSubgroup.subset_closure (by simp [m])
    have hY : (0,m) ∈ deepestPlane p k := AddSubgroup.subset_closure (by simp [m])
    have hh := (deepestPlane p k).add_mem
      (zmod_scale_mem _ (m,0) hX a) (zmod_scale_mem _ (0,m) hY b)
    have he : ((a : ZMod (p^(k+1))) * m, (b : ZMod (p^(k+1))) * m) = v :=
      Prod.ext ha.symm hb.symm
    rw [← he]
    simpa using hh


theorem reduceRing_surjective (p k : ℕ) :
    Function.Surjective (reduceRing p k) :=
  ZMod.castHom_surjective (pow_dvd_pow p (Nat.le_succ k))

theorem reduce_slope (p k : ℕ) (c : ZMod (p^(k+1))) :
    (slopeLine c).map (reducePlane p k) = slopeLine (reduceRing p k c) := by
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    have he := (mem_slope c x).1 hx
    apply (mem_slope _ _).2
    change reduceRing p k x.2 = reduceRing p k c * reduceRing p k x.1
    rw [he, map_mul]
  · intro hv
    have he := (mem_slope _ v).1 hv
    obtain ⟨x, hx⟩ := reduceRing_surjective p k v.1
    refine ⟨(x,c*x), (mem_slope _ _).2 rfl, ?_⟩
    apply Prod.ext
    · exact hx
    · change reduceRing p k (c*x) = v.2
      rw [map_mul, hx, he]

theorem reduce_vertical (p k : ℕ) (c : ZMod (p^(k+1))) :
    (verticalLine c).map (reducePlane p k) = verticalLine (reduceRing p k c) := by
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    have he := (mem_vertical c x).1 hx
    apply (mem_vertical _ _).2
    change reduceRing p k x.1 = reduceRing p k c * reduceRing p k x.2
    rw [he, map_mul]
  · intro hv
    have he := (mem_vertical _ v).1 hv
    obtain ⟨x, hx⟩ := reduceRing_surjective p k v.2
    refine ⟨(c*x,x), (mem_vertical _ _).2 rfl, ?_⟩
    apply Prod.ext
    · change reduceRing p k (c*x) = v.1
      rw [map_mul, hx, he]
    · exact hx

theorem reduce_primitive_line_surjective (p k : ℕ)
    (x : ZMod (p^k) ⊕ {c : ZMod (p^k) // ¬ IsUnit c}) :
    ∃ y : Direction p k, (directionLine y).map (reducePlane p k) = directionLine x := by
  rcases x with a | a
  · obtain ⟨b, hb⟩ := reduceRing_surjective p k a
    exact ⟨Sum.inl b, by simpa [directionLine, hb] using reduce_slope p k b⟩
  · obtain ⟨b, hb⟩ := reduceRing_surjective p k a.val
    have hn : ¬ IsUnit b := by
      intro hu
      exact a.property (hb ▸ hu.map (reduceRing p k))
    exact ⟨Sum.inr ⟨b,hn⟩, by simpa [directionLine, hb] using reduce_vertical p k b⟩

open scoped BigOperators

theorem primitive_sum_descends (p k : ℕ) (hp : p.Prime)
    [NeZero (p^(k+1))] [NeZero (p^k)] [Fintype (Direction p k)]
    (f : Direction p k → (ZMod (p^(k+1)) × ZMod (p^(k+1))) → ℤ)
    (hf : ∀ i, InvariantUnder (directionLine i) (f i))
    (hsum : ∑ i : Direction p k, f i ∈ periodicFunctions (reducePlane p k)) :
    ∃ g : Direction p k → (ZMod (p^k) × ZMod (p^k)) → ℤ,
      (∀ i, InvariantUnder ((directionLine i).map (reducePlane p k)) (g i)) ∧
      (∀ i, periodicPullback (reducePlane p k) (g i) = f i) ∧
      periodicPullback (reducePlane p k) (∑ i : Direction p k, g i) = ∑ i : Direction p k, f i := by
  apply periodic_sum_descends (reducePlane p k) (reducePlane_surjective p k)
    directionLine _ f hf hsum
  intro i j hij
  rw [← deepestPlane_eq_ker p k hp]
  exact deepestPlane_le_two_directions p k hp i j hij


theorem reduced_direction_range (p k : ℕ) :
    Set.range (fun i : Direction p k => (directionLine i).map (reducePlane p k)) =
      Set.range (directionLine (R := ZMod (p^k))) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨i, rfl⟩
    rw [directionLine_range]
    rcases i with c | c
    · change (slopeLine c).map (reducePlane p k) ∈ _
      rw [reduce_slope]
      exact ⟨_, 1, Or.inr isUnit_one, rfl⟩
    · change (verticalLine c.val).map (reducePlane p k) ∈ _
      rw [reduce_vertical]
      exact ⟨1, _, Or.inl isUnit_one, rfl⟩
  · rintro _ ⟨i, rfl⟩
    exact reduce_primitive_line_surjective p k i

theorem exact_primitive_periodic_intersection (p k : ℕ) (hp : p.Prime)
    [NeZero (p^(k+1))] [NeZero (p^k)]
    [Fintype (Direction p k)]
    [Fintype (ZMod (p^k) ⊕ {c : ZMod (p^k) // ¬ IsUnit c})] :
    directionSum (directionLine (R := ZMod (p^(k+1)))) ⊓
        periodicFunctions (reducePlane p k) =
      (directionSum (directionLine (R := ZMod (p^k)))).map
        (periodicPullback (reducePlane p k)) := by
  have hc : ∀ i j : Direction p k, i ≠ j →
      (reducePlane p k).ker ≤ directionLine i ⊔ directionLine j := by
    intro i j hij
    rw [← deepestPlane_eq_ker p k hp]
    exact deepestPlane_le_two_directions p k hp i j hij
  rw [primitive_span_intersection (reducePlane p k) (reducePlane_surjective p k) _ hc]
  rw [directionSum_congr_range _ _ (reduced_direction_range p k)]

#print axioms exact_primitive_periodic_intersection

end BurnsideRankTwo
