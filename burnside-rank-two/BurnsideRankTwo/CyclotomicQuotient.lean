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

noncomputable def cyclicQuotientEval (p k : ℕ) (hp : p.Prime) {ζ : K}
    [NeZero (p^(k+1))] (hζ : IsPrimitiveRoot ζ (p^(k+1))) :
    ((ZMod (p^(k+1)) → ℤ) ⧸ periodicFunctions (reduceRing p k).toAddMonoidHom) →+
       RootIntegerRing ζ :=
  QuotientAddGroup.lift _ (cyclicEvaluation (p^(k+1)) ζ)
    (le_of_eq (cyclicEvaluation_ker_eq_periodic p k hp hζ).symm)

theorem cyclicQuotientEval_mk (p k : ℕ) (hp : p.Prime) {ζ : K}
    [NeZero (p^(k+1))] (hζ : IsPrimitiveRoot ζ (p^(k+1)))
    (f : ZMod (p^(k+1)) → ℤ) :
    cyclicQuotientEval p k hp hζ (QuotientAddGroup.mk' _ f) =
      cyclicEvaluation (p^(k+1)) ζ f := rfl

theorem cyclicQuotientEval_injective (p k : ℕ) (hp : p.Prime) {ζ : K}
    [NeZero (p^(k+1))] (hζ : IsPrimitiveRoot ζ (p^(k+1))) :
    Function.Injective (cyclicQuotientEval p k hp hζ) := by
  intro x y he
  obtain ⟨f,rfl⟩ := QuotientAddGroup.mk'_surjective (periodicFunctions (reduceRing p k).toAddMonoidHom) x
  obtain ⟨g,rfl⟩ := QuotientAddGroup.mk'_surjective (periodicFunctions (reduceRing p k).toAddMonoidHom) y
  rw [cyclicQuotientEval_mk, cyclicQuotientEval_mk] at he
  have hh : f-g ∈ (cyclicEvaluation (p^(k+1)) ζ).ker := by
    change cyclicEvaluation (p^(k+1)) ζ (f-g) = 0
    rw [map_sub,he,sub_self]
  rw [cyclicEvaluation_ker_eq_periodic p k hp hζ,← QuotientAddGroup.ker_mk' (periodicFunctions (reduceRing p k).toAddMonoidHom)] at hh
  change QuotientAddGroup.mk' (periodicFunctions (reduceRing p k).toAddMonoidHom) (f-g) = 0 at hh
  rw [map_sub] at hh
  exact sub_eq_zero.mp hh

theorem cyclicQuotientEval_surjective (p k : ℕ) (hp : p.Prime) {ζ : K}
    [NeZero (p^(k+1))] (hζ : IsPrimitiveRoot ζ (p^(k+1))) :
    Function.Surjective (cyclicQuotientEval p k hp hζ) := by
  intro x
  obtain ⟨f,hf⟩ := cyclicEvaluation_surjective hζ x
  exact ⟨QuotientAddGroup.mk' _ f,hf⟩

noncomputable def cyclicQuotientEvalEquiv (p k : ℕ) (hp : p.Prime) {ζ : K}
    [NeZero (p^(k+1))] (hζ : IsPrimitiveRoot ζ (p^(k+1))) :
    ((ZMod (p^(k+1)) → ℤ) ⧸ periodicFunctions (reduceRing p k).toAddMonoidHom) ≃+
       RootIntegerRing ζ :=
  AddEquiv.ofBijective (cyclicQuotientEval p k hp hζ)
    ⟨cyclicQuotientEval_injective p k hp hζ,cyclicQuotientEval_surjective p k hp hζ⟩

theorem integerRoot_pow_zmod_add {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (u v : ZMod n) :
    (integerRoot ζ)^(u+v).val =
      (integerRoot ζ)^u.val * (integerRoot ζ)^v.val := by
  rw [ZMod.val_add, modpow_monoid (integerRoot_primitive hζ).pow_eq_one,pow_add]

theorem cyclicCharacter_shift_eval {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (t : ZMod n) (f : ZMod n → ℤ) :
    cyclicEvaluation n ζ (fun x => f (x+t)) =
      (integerRoot ζ)^(-t).val * cyclicEvaluation n ζ f := by
  classical
  change (∑ x : ZMod n, (f (x+t) : RootIntegerRing ζ)*(integerRoot ζ)^x.val) =
    (integerRoot ζ)^(-t).val * (∑ x : ZMod n, (f x : RootIntegerRing ζ)*(integerRoot ζ)^x.val)
  calc
    _ = ∑ x : ZMod n, (integerRoot ζ)^(-t).val *
        ((f (x+t) : RootIntegerRing ζ)*(integerRoot ζ)^(x+t).val) := by
      apply Finset.sum_congr rfl
      intro x _
      have h := integerRoot_pow_zmod_add hζ (-t) (x+t)
      rw [show -t+(x+t)=x by abel] at h
      rw [h]
      ring
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      exact Fintype.sum_equiv (Equiv.addRight t) _ _ (by intro x; rfl)

theorem cyclicCharacter_step_difference_eval {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (t : ZMod n) (f : ZMod n → ℤ) :
    cyclicEvaluation n ζ (fun x => f (x+t)-f x) =
      ((integerRoot ζ)^(-t).val-1)*cyclicEvaluation n ζ f := by
  change cyclicEvaluation n ζ ((fun x => f (x+t)) - f) = _
  rw [map_sub,cyclicCharacter_shift_eval hζ]
  ring

#print axioms cyclicCharacter_step_difference_eval

#print axioms cyclicQuotientEvalEquiv

#print axioms cyclic_periodic_quotient_equiv_rootInteger

end BurnsideRankTwo
