module

public import BurnsideRankTwo.DirectionTransfer
public import BurnsideRankTwo.CosetTransfer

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
  rw [reduceRing_natCast, ZMod.natCast_eq_zero_iff]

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
    rcases hv with rfl | rfl <;>
      change (_, _) = (0, 0) <;> simp [reduceRing_power]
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

end BurnsideRankTwo
