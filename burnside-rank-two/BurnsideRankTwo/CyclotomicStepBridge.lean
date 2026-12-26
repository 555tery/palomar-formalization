module

public import BurnsideRankTwo.CyclotomicQuotient
public import BurnsideRankTwo.CyclicQuotientKernel

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable {K : Type} [Field K] [CharZero K]

abbrev RootCyclicQ (p k : ℕ) :=
  (ZMod (p^(k+1)) → ℤ) ⧸ periodicFunctions (reduceRing p k).toAddMonoidHom

def cyclicReverseArray (n : ℕ) : (ZMod n→ℤ) →+ (ZMod n→ℤ) where
  toFun f x := f (-x)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem cyclicReverse_preserves {B : Type*} [AddCommGroup B] 
    (n : ℕ) (q : ZMod n →+ B) (f : ZMod n→ℤ) (hf : f ∈ periodicFunctions q) :
    cyclicReverseArray n f ∈ periodicFunctions q := by
  intro x t ht
  change f (-(x+t)) = f (-x)
  rw [neg_add]
  exact hf (-x) (-t) (by rw [map_neg,ht,neg_zero])

def cyclicReverseQuotient {B : Type*} [AddCommGroup B]
    (n : ℕ) (q : ZMod n →+ B) :
    ((ZMod n→ℤ) ⧸ periodicFunctions q) →+ ((ZMod n→ℤ) ⧸ periodicFunctions q) :=
  QuotientAddGroup.map (periodicFunctions q) (periodicFunctions q) (cyclicReverseArray n)
    (fun f hf => cyclicReverse_preserves n q f hf)

theorem cyclicReverseQuotient_involutive {B : Type*} [AddCommGroup B]
    (n : ℕ) (q : ZMod n →+ B) : Function.Involutive (cyclicReverseQuotient n q) := by
  intro x
  obtain ⟨f,rfl⟩ := QuotientAddGroup.mk'_surjective (periodicFunctions q) x
  change QuotientAddGroup.mk' _ (cyclicReverseArray n (cyclicReverseArray n f)) = QuotientAddGroup.mk' _ f
  congr 1
  funext a
  change f (- -a)=f a
  rw [neg_neg]

noncomputable def cyclicQuotientEvalReverse (p k : ℕ) (hp : p.Prime) {ζ : K}
    [NeZero (p^(k+1))] (hζ : IsPrimitiveRoot ζ (p^(k+1))) :
    RootCyclicQ p k →+ RootIntegerRing ζ :=
  (cyclicQuotientEval p k hp hζ).comp (cyclicReverseQuotient (p^(k+1)) (reduceRing p k).toAddMonoidHom)

theorem cyclicQuotientEvalReverse_injective (p k : ℕ) (hp : p.Prime) {ζ : K}
    [NeZero (p^(k+1))] (hζ : IsPrimitiveRoot ζ (p^(k+1))) :
    Function.Injective (cyclicQuotientEvalReverse p k hp hζ) :=
  (cyclicQuotientEval_injective p k hp hζ).comp
    (cyclicReverseQuotient_involutive _ _).injective

theorem cyclicQuotientEvalReverse_surjective (p k : ℕ) (hp : p.Prime) {ζ : K}
    [NeZero (p^(k+1))] (hζ : IsPrimitiveRoot ζ (p^(k+1))) :
    Function.Surjective (cyclicQuotientEvalReverse p k hp hζ) :=
  (cyclicQuotientEval_surjective p k hp hζ).comp
    (cyclicReverseQuotient_involutive _ _).surjective

theorem cyclicQuotientEvalReverse_mk (p k : ℕ) (hp : p.Prime) {ζ : K}
    [NeZero (p^(k+1))] (hζ : IsPrimitiveRoot ζ (p^(k+1)))
    (f : ZMod (p^(k+1)) → ℤ) :
    cyclicQuotientEvalReverse p k hp hζ (QuotientAddGroup.mk' _ f) =
      cyclicEvaluation (p^(k+1)) ζ (cyclicReverseArray (p^(k+1)) f) := rfl

theorem cyclicQuotientEval_step (p k r : ℕ) (hp : p.Prime) {ζ : K}
    [NeZero (p^(k+1))] (hζ : IsPrimitiveRoot ζ (p^(k+1))) (u : RootCyclicQ p k) :
    cyclicQuotientEval p k hp hζ
        (cyclicQuotientStepDifference (p^(k+1)) r (reduceRing p k).toAddMonoidHom u) =
      ((integerRoot ζ)^(-(r : ZMod (p^(k+1)))).val-1)*cyclicQuotientEval p k hp hζ u := by
  obtain ⟨f,rfl⟩ := QuotientAddGroup.mk'_surjective (periodicFunctions (reduceRing p k).toAddMonoidHom) u
  change cyclicEvaluation (p^(k+1)) ζ (cyclicStepDifference (p^(k+1)) r f) = _
  rw [cyclicQuotientEval_mk]
  exact cyclicCharacter_step_difference_eval hζ (r : ZMod (p^(k+1))) f

theorem reverse_stepDifference (n r : ℕ) (f : ZMod n→ℤ) :
    cyclicReverseArray n (cyclicStepDifference n r f) =
      fun x => cyclicReverseArray n f (x-(r : ZMod n))-cyclicReverseArray n f x := by
  funext x
  change f (-x+(r : ZMod n))-f (-x) = f (-(x-(r : ZMod n)))-f (-x)
  have he : -(x-(r : ZMod n)) = -x+(r : ZMod n) := by abel
  rw [he]

theorem cyclicQuotientEvalReverse_step (p k r : ℕ) (hp : p.Prime) {ζ : K}
    [NeZero (p^(k+1))] (hζ : IsPrimitiveRoot ζ (p^(k+1))) (u : RootCyclicQ p k) :
    cyclicQuotientEvalReverse p k hp hζ
        (cyclicQuotientStepDifference (p^(k+1)) r (reduceRing p k).toAddMonoidHom u) =
      ((integerRoot ζ)^(r : ZMod (p^(k+1))).val-1)*cyclicQuotientEvalReverse p k hp hζ u := by
  obtain ⟨f,rfl⟩ := QuotientAddGroup.mk'_surjective (periodicFunctions (reduceRing p k).toAddMonoidHom) u
  change cyclicEvaluation (p^(k+1)) ζ (cyclicReverseArray _ (cyclicStepDifference _ _ f)) = _
  rw [cyclicQuotientEvalReverse_mk,reverse_stepDifference]
  simpa [sub_eq_add_neg,neg_neg] using cyclicCharacter_step_difference_eval hζ
    (-(r : ZMod (p^(k+1)))) (cyclicReverseArray (p^(k+1)) f)

theorem cyclicStepDifference_one (n : ℕ) : cyclicStepDifference n 1 = cyclicDifference n := by
  ext f x
  change f (x+((1 : ℕ) : ZMod n))-f x = f (x+1)-f x
  simp

theorem cyclicQuotientStepDifference_one {B : Type*} [AddCommGroup B]
    (n : ℕ) (q : ZMod n →+ B) :
    cyclicQuotientStepDifference n 1 q = cyclicQuotientDifference n q := by
  apply AddMonoidHom.ext
  intro u
  obtain ⟨f,rfl⟩ := QuotientAddGroup.mk'_surjective (periodicFunctions q) u
  change QuotientAddGroup.mk' _ (cyclicStepDifference n 1 f) = QuotientAddGroup.mk' _ (cyclicDifference n f)
  rw [cyclicStepDifference_one]

theorem cyclicQuotientEvalReverse_difference (p k : ℕ) (hp : p.Prime) {ζ : K}
    [NeZero (p^(k+1))] (hζ : IsPrimitiveRoot ζ (p^(k+1))) (u : RootCyclicQ p k) :
    cyclicQuotientEvalReverse p k hp hζ
        (cyclicQuotientDifference (p^(k+1)) (reduceRing p k).toAddMonoidHom u) =
      (integerRoot ζ-1)*cyclicQuotientEvalReverse p k hp hζ u := by
  rw [← cyclicQuotientStepDifference_one (p^(k+1)) (reduceRing p k).toAddMonoidHom]
  rw [cyclicQuotientEvalReverse_step p k 1 hp hζ, Nat.cast_one, root_pow_val_one (integerRoot_primitive hζ).pow_eq_one]

#print axioms cyclicQuotientEvalReverse_step
#print axioms cyclicQuotientEvalReverse_difference

end BurnsideRankTwo
