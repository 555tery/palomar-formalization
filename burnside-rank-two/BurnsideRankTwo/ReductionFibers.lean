module

public import BurnsideRankTwo.Inflation

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

theorem fiber_card_of_surjection {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (q : A →+ B) (hq : Function.Surjective q) (b : B) :
    Nat.card {a : A // q a = b} = Nat.card q.ker := by
  obtain ⟨x,hx⟩ := hq b
  let e : q.ker ≃ {a : A // q a = b} :=
    { toFun := fun u => ⟨x+u.val, by rw [map_add, hx, show q u.val = 0 from u.property, add_zero]⟩
      invFun := fun u => ⟨u.val-x, by change q (u.val-x) = 0; rw [map_sub,u.property,hx,sub_self]⟩
      left_inv := fun u => Subtype.ext (by change x + u.val - x = u.val; abel)
      right_inv := fun u => Subtype.ext (by change x + (u.val-x) = u.val; abel) }
  exact Nat.card_congr e.symm

theorem reduction_fiber_card (p k : ℕ) (hp : p.Prime) (b : ZMod (p^k)) :
    Nat.card {a : ZMod (p^(k+1)) // reduceRing p k a = b} = p := by
  letI : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  letI : NeZero (p^(k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let q := (reduceRing p k).toAddMonoidHom
  have he := AddSubgroup.card_ker_mul_card_of_surjective (f := q) (reduceRing_surjective p k)
  have hm : Nat.card (ZMod (p^k)) = p^k := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hn : Nat.card (ZMod (p^(k+1))) = p^(k+1) := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have he' : Nat.card q.ker * p^k = p * p^k := by
    calc
      _ = Nat.card q.ker * Nat.card (ZMod (p^k)) := by rw [hm]
      _ = Nat.card (ZMod (p^(k+1))) := he
      _ = p^(k+1) := hn
      _ = _ := by ring
  exact (fiber_card_of_surjection q (reduceRing_surjective p k) b).trans
    (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) he')

theorem reduction_unit_iff (p k : ℕ) (hp : p.Prime) (x : ZMod (p^(k+2))) :
    IsUnit (reduceRing p (k+1) x) ↔ IsUnit x := by
  letI : NeZero (p^(k+2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨a,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [reduceRing_natCast,
    ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega),
    ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)]

def reduceNonunit (p k : ℕ) (hp : p.Prime)
    (x : {c : ZMod (p^(k+2)) // ¬ IsUnit c}) :
    {c : ZMod (p^(k+1)) // ¬ IsUnit c} :=
  ⟨reduceRing p (k+1) x.val, fun hu => x.property ((reduction_unit_iff p k hp x.val).1 hu)⟩

theorem reduction_nonunit_fiber_card (p k : ℕ) (hp : p.Prime)
    (b : {c : ZMod (p^(k+1)) // ¬ IsUnit c}) :
    Nat.card {a // reduceNonunit p k hp a = b} = p := by
  let e : {a // reduceNonunit p k hp a = b} ≃
      {a : ZMod (p^(k+2)) // reduceRing p (k+1) a = b.val} :=
    { toFun := fun x => ⟨x.val.val,congrArg Subtype.val x.property⟩
      invFun := fun x => ⟨⟨x.val,fun hu => b.property
          (x.property ▸ (reduction_unit_iff p k hp x.val).2 hu)⟩,
          Subtype.ext x.property⟩
      left_inv := fun x => Subtype.ext (Subtype.ext rfl)
      right_inv := fun x => Subtype.ext rfl }
  exact (Nat.card_congr e).trans (reduction_fiber_card p (k+1) hp b.val)

theorem sum_uniform_fibers {X Y : Type*} [Fintype X] [Fintype Y]
    (q : X → Y) (p : ℕ) (hc : ∀ b : Y, Nat.card {a // q a = b} = p)
    (f : Y → ℤ) :
    (∑ a : X, f (q a)) = (p : ℤ) * ∑ b : Y, f b := by
  classical
  rw [← Fintype.sum_fiberwise' q f, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hc, nsmul_eq_mul]

end BurnsideRankTwo
