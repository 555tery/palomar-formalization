module

public import BurnsideRankTwo.LineMultiplicity

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

noncomputable def traceResidual (p k : ℕ) [Fact p.Prime]
    (v : ZMod (p^(k+1)) × ZMod (p^(k+1))) : ℤ := by
  classical
  exact lineMultiplicity p k v - if v = 0 then ((p^(k+1) : ℕ) : ℤ) else 0

theorem inflate_zero (p k : ℕ) (hp : p.Prime) : inflate p k 0 = 0 := by
  simp [inflate]

theorem nonunit_zero_at_prime (p : ℕ) (hp : p.Prime)
    (x : ZMod (p^(0+1))) (hx : ¬ IsUnit x) : x = 0 := by
  obtain ⟨y,hy⟩ := inflate_surj_nonunit p 0 hp x hx
  letI : NeZero (p^0) := ⟨by simp⟩
  have he : y = 0 := by
    apply (ZMod.val_eq_zero y).1
    have hh := ZMod.val_lt y
    simp only [pow_zero] at hh
    omega
  rw [he, inflate_zero p 0 hp] at hy
  exact hy.symm

theorem prime_zero_nonunit (p k : ℕ) (hp : p.Prime) :
    ¬ IsUnit (0 : ZMod (p^(k+1))) := by
  simpa [inflate_zero p k hp] using inflate_nonunit p k hp 0

theorem traceResidual_of_unit (p k : ℕ) [Fact p.Prime]
    (v : ZMod (p^(k+1)) × ZMod (p^(k+1)))
    (hu : IsUnit v.1 ∨ IsUnit v.2) : traceResidual p k v = 1 := by
  classical
  have hv : v ≠ 0 := by
    intro he
    rw [he] at hu
    exact hu.elim (prime_zero_nonunit p k Fact.out) (prime_zero_nonunit p k Fact.out)
  rw [traceResidual, if_neg hv, lineMultiplicity_unit p k v hu, sub_zero]

theorem traceResidual_base (p : ℕ) [Fact p.Prime]
    (v : ZMod (p^(0+1)) × ZMod (p^(0+1))) : traceResidual p 0 v = 1 := by
  classical
  by_cases hv : v = 0
  · rw [hv, traceResidual, if_pos rfl, lineMultiplicity_zero p 0 Fact.out]
    simp
  · apply traceResidual_of_unit
    by_contra hn
    push_neg at hn
    exact hv (Prod.ext (nonunit_zero_at_prime p Fact.out _ hn.1)
      (nonunit_zero_at_prime p Fact.out _ hn.2))

theorem traceResidual_inflate (p k : ℕ) [Fact p.Prime]
    (x y : ZMod (p^(k+1))) :
    traceResidual p (k+1) (inflate p (k+1) x, inflate p (k+1) y) =
      (p : ℤ) * traceResidual p k (x,y) := by
  classical
  have he : (inflate p (k+1) x, inflate p (k+1) y) = (0,0) ↔ (x,y) = (0,0) := by
    constructor
    · intro h
      apply Prod.ext
      · apply inflate_injective p (k+1) Fact.out
        rw [inflate_zero p (k+1) Fact.out]
        exact congrArg Prod.fst h
      · apply inflate_injective p (k+1) Fact.out
        rw [inflate_zero p (k+1) Fact.out]
        exact congrArg Prod.snd h
    · intro h
      have hx := congrArg Prod.fst h
      have hy := congrArg Prod.snd h
      change x=0 at hx
      change y=0 at hy
      simp [hx,hy,inflate_zero p (k+1) Fact.out]
  simp only [traceResidual, lineMultiplicity_inflate p k Fact.out]
  change _ - (if (inflate p (k+1) x, inflate p (k+1) y) = (0,0) then _ else _) =
    (p : ℤ) * (_ - if (x,y) = (0,0) then _ else _)
  by_cases hz : (x,y) = (0,0)
  · have hz' := he.mpr hz
    simp only [if_pos hz, if_pos hz']
    push_cast
    have hpow : (p : ℤ)^(k+1+1) = (p : ℤ) * (p : ℤ)^(k+1) := by ring
    rw [hpow]
    ring
  · have hz' := mt he.mp hz
    simp [hz,hz']

theorem traceResidual_same_fiber (p : ℕ) [Fact p.Prime] (k : ℕ)
    (v w : ZMod (p^(k+1)) × ZMod (p^(k+1)))
    (he : reducePlane p k v = reducePlane p k w) :
    traceResidual p k v = traceResidual p k w := by
  induction k with
  | zero => rw [traceResidual_base, traceResidual_base]
  | succ k ih =>
    have h1 : reduceRing p (k+1) v.1 = reduceRing p (k+1) w.1 := congrArg Prod.fst he
    have h2 : reduceRing p (k+1) v.2 = reduceRing p (k+1) w.2 := congrArg Prod.snd he
    have h1u : IsUnit v.1 ↔ IsUnit w.1 := by
      rw [← reduction_unit_iff p k Fact.out v.1, ← reduction_unit_iff p k Fact.out w.1, h1]
    have h2u : IsUnit v.2 ↔ IsUnit w.2 := by
      rw [← reduction_unit_iff p k Fact.out v.2, ← reduction_unit_iff p k Fact.out w.2, h2]
    by_cases hu : IsUnit v.1 ∨ IsUnit v.2
    · have hw : IsUnit w.1 ∨ IsUnit w.2 := hu.imp h1u.mp h2u.mp
      rw [traceResidual_of_unit p _ v hu, traceResidual_of_unit p _ w hw]
    · push_neg at hu
      obtain ⟨a,ha⟩ := inflate_surj_nonunit p (k+1) Fact.out v.1 hu.1
      obtain ⟨b,hb⟩ := inflate_surj_nonunit p (k+1) Fact.out v.2 hu.2
      obtain ⟨c,hc⟩ := inflate_surj_nonunit p (k+1) Fact.out w.1 (fun hw => hu.1 (h1u.mpr hw))
      obtain ⟨d,hd⟩ := inflate_surj_nonunit p (k+1) Fact.out w.2 (fun hw => hu.2 (h2u.mpr hw))
      have hv : (inflate p (k+1) a, inflate p (k+1) b) = v := Prod.ext ha hb
      have hw : (inflate p (k+1) c, inflate p (k+1) d) = w := Prod.ext hc hd
      rw [← hv, ← hw, traceResidual_inflate, traceResidual_inflate]
      congr 1
      apply ih (a,b) (c,d)
      apply Prod.ext
      · change reduceRing p k a = reduceRing p k c
        apply inflate_injective p k Fact.out
        rw [← inflate_reduce p k Fact.out, ← inflate_reduce p k Fact.out, ha,hc,h1]
      · change reduceRing p k b = reduceRing p k d
        apply inflate_injective p k Fact.out
        rw [← inflate_reduce p k Fact.out, ← inflate_reduce p k Fact.out, hb,hd,h2]

end BurnsideRankTwo
