module

public import BurnsideRankTwo.PrimePowerReduction

@[expose] public section

namespace BurnsideRankTwo

def inflate (p k : ℕ) (x : ZMod (p^k)) : ZMod (p^(k+1)) :=
  ((p * x.val : ℕ) : ZMod (p^(k+1)))

theorem inflate_natCast (p k a : ℕ) :
    inflate p k (a : ZMod (p^k)) = ((p*a : ℕ) : ZMod (p^(k+1))) := by
  rw [inflate, ZMod.val_natCast]
  have h : p * (a % p^k) + p^(k+1) * (a / p^k) = p*a := by
    calc
      _ = p * (a % p^k + p^k * (a / p^k)) := by rw [pow_succ]; ring
      _ = _ := by rw [Nat.mod_add_div]
  have hh := congrArg (fun x : ℕ => (x : ZMod (p^(k+1)))) h
  simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] using hh

theorem inflate_val (p k : ℕ) (hp : p.Prime) (x : ZMod (p^k)) :
    (inflate p k x).val = p * x.val := by
  letI : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  apply ZMod.val_natCast_of_lt
  rw [pow_succ, mul_comm (p^k) p]
  exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) hp.pos

theorem inflate_injective (p k : ℕ) (hp : p.Prime) :
    Function.Injective (inflate p k) := by
  letI : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  intro x y he
  have hh := congrArg ZMod.val he
  rw [inflate_val p k hp, inflate_val p k hp] at hh
  have hv : x.val = y.val := Nat.eq_of_mul_eq_mul_left hp.pos hh
  rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, hv]

theorem inflate_add (p k : ℕ) (hp : p.Prime) (x y : ZMod (p^k)) :
    inflate p k (x+y) = inflate p k x + inflate p k y := by
  letI : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨a,rfl⟩ := ZMod.natCast_zmod_surjective x
  obtain ⟨b,rfl⟩ := ZMod.natCast_zmod_surjective y
  rw [← Nat.cast_add, inflate_natCast, inflate_natCast, inflate_natCast,
    Nat.mul_add, Nat.cast_add]

theorem inflate_mul (p k : ℕ) (hp : p.Prime)
    (c : ZMod (p^(k+1))) (x : ZMod (p^k)) :
    inflate p k (reduceRing p k c * x) = c * inflate p k x := by
  letI : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  letI : NeZero (p^(k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨a,rfl⟩ := ZMod.natCast_zmod_surjective c
  obtain ⟨b,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [reduceRing_natCast, ← Nat.cast_mul, inflate_natCast, inflate_natCast]
  push_cast
  ring

theorem inflate_nonunit (p k : ℕ) (hp : p.Prime) (x : ZMod (p^k)) :
    ¬ IsUnit (inflate p k x) := by
  exact fun hu => (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).1 hu
    (dvd_mul_right p x.val)

theorem inflate_surj_nonunit (p k : ℕ) (hp : p.Prime) (x : ZMod (p^(k+1))) (hx : ¬ IsUnit x) :
    ∃ y : ZMod (p^k), inflate p k y = x := by
  letI : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨i,hi⟩ := (nonunitEquiv p k hp).surjective ⟨x,hx⟩
  refine ⟨(i.val : ZMod (p^k)), ?_⟩
  rw [inflate_natCast]
  exact congrArg Subtype.val hi

theorem inflate_slope_iff (p k : ℕ) (hp : p.Prime)
    (c : ZMod (p^(k+1))) (x y : ZMod (p^k)) :
    (inflate p k x, inflate p k y) ∈ slopeLine c ↔
      (x,y) ∈ slopeLine (reduceRing p k c) := by
  rw [mem_slope, mem_slope, ← inflate_mul p k hp]
  exact (inflate_injective p k hp).eq_iff

theorem inflate_vertical_iff (p k : ℕ) (hp : p.Prime)
    (c : ZMod (p^(k+1))) (x y : ZMod (p^k)) :
    (inflate p k x, inflate p k y) ∈ verticalLine c ↔
      (x,y) ∈ verticalLine (reduceRing p k c) := by
  rw [mem_vertical, mem_vertical, ← inflate_mul p k hp]
  exact (inflate_injective p k hp).eq_iff

end BurnsideRankTwo
