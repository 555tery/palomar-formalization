module

public import BurnsideRankTwo.RootIntegerSaturation
public import BurnsideRankTwo.CyclotomicPeriodic
public import BurnsideRankTwo.PrimePowerReduction

@[expose] public section

namespace BurnsideRankTwo

open Polynomial
open scoped BigOperators Polynomial

variable {K : Type} [Field K] [CharZero K]

noncomputable def cyclicEvaluation (n : ℕ) [NeZero n] (ζ : K) :
    (ZMod n → ℤ) →+ RootIntegerRing ζ where
  toFun f := ∑ x : ZMod n, (f x : RootIntegerRing ζ) * (integerRoot ζ)^x.val
  map_zero' := by simp
  map_add' f g := by simp [Int.cast_add,add_mul,Finset.sum_add_distrib]

theorem cyclicPoly_eval_sum (n : ℕ) [NeZero n] (ζ : K) (f : ZMod n → ℤ) :
    aeval ζ (cyclicPoly n f) = ∑ x : ZMod n, (f x : K)*ζ^x.val := by
  classical
  simp only [cyclicPoly,arrayPolynomial,map_sum,map_mul,map_pow,aeval_C,aeval_X]
  symm
  apply Finset.sum_bij (fun (x : ZMod n) _ => ⟨x.val,ZMod.val_lt x⟩)
  · intro x _
    exact Finset.mem_univ _
  · intro x _ y _ h
    have he := congrArg Fin.val h
    calc
      x = (x.val : ZMod n) := (ZMod.natCast_zmod_val x).symm
      _ = (y.val : ZMod n) := congrArg (fun r : ℕ => (r : ZMod n)) he
      _ = y := ZMod.natCast_zmod_val y
  · intro i _
    exact ⟨(i.val : ZMod n),Finset.mem_univ _,Fin.ext (ZMod.val_natCast_of_lt i.isLt)⟩
  · intro x _
    simp [ZMod.natCast_zmod_val]

theorem cyclicEvaluation_apply_coe (n : ℕ) [NeZero n] (ζ : K) (f : ZMod n → ℤ) :
    ((cyclicEvaluation n ζ f : RootIntegerRing ζ) : K) = aeval ζ (cyclicPoly n f) := by
  rw [cyclicPoly_eval_sum]
  change ((∑ x : ZMod n, (f x : RootIntegerRing ζ) * (integerRoot ζ)^x.val : RootIntegerRing ζ) : K) = _
  push_cast
  rfl

theorem cyclic_period_iff_periodicFunctions (p k : ℕ) (hp : p.Prime)
    (f : ZMod (p^(k+1)) → ℤ) :
    (∀ x : ZMod (p^(k+1)), f (x + (p^k : ℕ)) = f x) ↔
      f ∈ periodicFunctions (reduceRing p k).toAddMonoidHom := by
  constructor
  · intro h x t ht
    obtain ⟨a,ha⟩ := reduceRing_zero_multiple p k hp t ht
    have hiter : ∀ b : ℕ, f (x + (b : ZMod (p^(k+1))) * ((p^k : ℕ) : ZMod (p^(k+1)))) = f x := by
      intro b
      induction b with
      | zero => simp
      | succ b ih =>
        rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,h,ih]
    rw [ha]
    exact hiter a
  · intro h x
    exact h x _ (reduceRing_power p k)

theorem cyclicEvaluation_ker_eq_periodic (p k : ℕ) (hp : p.Prime) {ζ : K}
    [NeZero (p^(k+1))] (hζ : IsPrimitiveRoot ζ (p^(k+1))) :
    (cyclicEvaluation (p^(k+1)) ζ).ker = periodicFunctions (reduceRing p k).toAddMonoidHom := by
  ext f
  rw [AddMonoidHom.mem_ker, ← cyclic_period_iff_periodicFunctions p k hp f,
    ← cyclic_poly_eval_iff_period p k hp hζ f, ← cyclicEvaluation_apply_coe]
  constructor
  · intro h
    exact congrArg Subtype.val h
  · intro h
    exact Subtype.ext h

theorem cyclicEvaluation_surjective {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    Function.Surjective (cyclicEvaluation n ζ) := by
  classical
  have hle : rootPowerSpan (integerRoot ζ) ≤ (cyclicEvaluation n ζ).range := by
    unfold rootPowerSpan
    rw [AddSubgroup.closure_le]
    rintro _ ⟨k,rfl⟩
    refine ⟨fun x => if x=(k : ZMod n) then 1 else 0,?_⟩
    change (∑ x : ZMod n, ((if x=(k : ZMod n) then 1 else 0 : ℤ) : RootIntegerRing ζ)
      * (integerRoot ζ)^x.val) = (integerRoot ζ)^k
    rw [Finset.sum_eq_single (k : ZMod n)]
    · simp [ZMod.val_natCast, modpow_monoid (integerRoot_primitive hζ).pow_eq_one]
    · intro x _ hx
      simp [hx]
    · simp
  rw [integerRoot_span_top] at hle
  intro z
  exact hle (show z ∈ (⊤ : AddSubgroup (RootIntegerRing ζ)) from trivial)

noncomputable def cyclic_periodic_quotient_equiv_rootInteger (p k : ℕ) (hp : p.Prime) {ζ : K}
    [NeZero (p^(k+1))] (hζ : IsPrimitiveRoot ζ (p^(k+1))) :
    ((ZMod (p^(k+1)) → ℤ) ⧸ periodicFunctions (reduceRing p k).toAddMonoidHom) ≃+
       RootIntegerRing ζ := by
  rw [← cyclicEvaluation_ker_eq_periodic p k hp hζ]
  exact QuotientAddGroup.quotientKerEquivOfSurjective _ (cyclicEvaluation_surjective hζ)

#print axioms cyclic_periodic_quotient_equiv_rootInteger

end BurnsideRankTwo
