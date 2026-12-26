module

public import BurnsideRankTwo.ScalarFiber

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators Matrix

abbrev FullFiber (B : Type*) (d : ℕ) := B × Fin (d+1) → ℤ
abbrev QuotFiber (B : Type*) (d : ℕ) := B × Fin d → ℤ

variable (B C : Type*) (d e : ℕ)

def fiberSection : QuotFiber B d →+ FullFiber B d where
  toFun f := fiberExtend B d f 0
  map_zero' := by
    funext x
    rcases x with ⟨b,i⟩
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_add' f g := by
    funext x
    rcases x with ⟨b,i⟩
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

@[simp] theorem fiberDiff_section (f : QuotFiber B d) :
    fiberDiff B d (fiberSection B d f) = f := by
  ext x
  simp [fiberDiff, fiberSection]

def fiberRestriction : FullFiber B d →+ QuotFiber B d where
  toFun f x := f (x.1,x.2.castSucc)
  map_zero' := rfl
  map_add' _ _ := rfl

def dualLiftHom : QuotFiber B d →+ FullFiber B d where
  toFun := fiberDualLift B d
  map_zero' := by
    funext x
    rcases x with ⟨b,i⟩
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [fiberDualLift]
  map_add' f g := by
    funext x
    rcases x with ⟨b,i⟩
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp [fiberDualLift, Finset.sum_add_distrib, neg_add, add_comm]

@[simp] theorem fiberRestriction_dualLift (f : QuotFiber B d) :
    fiberRestriction B d (dualLiftHom B d f) = f := by
  ext x
  simp [fiberRestriction, dualLiftHom, fiberDualLift]

theorem dualLift_restriction (f : FullFiber B d) (hf : f ∈ fiberZeroSum B d) :
    dualLiftHom B d (fiberRestriction B d f) = f :=
  fiberZeroSum_basis B d f hf

def zeroSumCoord : QuotFiber B d →+ QuotFiber B d :=
  (fiberDiff B d).comp (dualLiftHom B d)

theorem zeroSumCoord_range : (zeroSumCoord B d).range =
    (fiberZeroSum B d).map (fiberDiff B d) := by
  ext f
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨dualLiftHom B d g, dualLift_mem_zeroSum B d g, rfl⟩
  · rintro ⟨g,hg,rfl⟩
    exact ⟨fiberRestriction B d g, by
      change fiberDiff B d (dualLiftHom B d (fiberRestriction B d g)) = _
      rw [dualLift_restriction B d g hg]⟩

theorem zeroSumCoord_injective : Function.Injective (zeroSumCoord B d) := by
  intro f g h
  have he : zeroSumCoord B d (f-g) = 0 := by rw [map_sub,h,sub_self]
  have hs : fiberDiff B d (dualLiftHom B d (f-g)) = 0 := he
  let v := dualLiftHom B d (f-g)
  have hv : v ∈ fiberZeroSum B d := dualLift_mem_zeroSum B d _
  have hzero : v = 0 := by
    funext x
    rcases x with ⟨b,i⟩
    have hh := congrFun hv b
    change (∑ j : Fin (d+1), v (b,j)) = 0 at hh
    have hconst (j : Fin d) : v (b,j.castSucc) = v (b,Fin.last d) := by
      have hh' := congrFun hs (b,j)
      exact sub_eq_zero.mp hh'
    rw [Fin.sum_univ_castSucc] at hh
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hh
    have hz : v (b,Fin.last d) = 0 := by
      nlinarith
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hz
    · exact (hconst j).trans hz
  have hh := congrArg (fiberRestriction B d) hzero
  change fiberRestriction B d (dualLiftHom B d (f-g)) = _ at hh
  rw [fiberRestriction_dualLift, map_zero] at hh
  exact sub_eq_zero.mp hh

theorem zeroSumCoord_index [Fintype B] (hd : 0 < d) :
    (zeroSumCoord B d).range.index = (d+1)^Fintype.card B := by
  rw [zeroSumCoord_range, fiberZeroSum_index B d hd]

def quotientFiberMap (F : FullFiber B d →+ FullFiber C e) :
    QuotFiber B d →+ QuotFiber C e :=
  (fiberDiff C e).comp (F.comp (fiberSection B d))

def dualFiberMap (J : FullFiber C e →+ FullFiber B d) :
    QuotFiber C e →+ QuotFiber B d :=
  (fiberRestriction B d).comp (J.comp (dualLiftHom C e))

theorem quotientFiberMap_descends (F : FullFiber B d →+ FullFiber C e)
    (hF : ∀ z, fiberDiff B d z = 0 → fiberDiff C e (F z) = 0)
    (f : FullFiber B d) :
    quotientFiberMap B C d e F (fiberDiff B d f) =
      fiberDiff C e (F f) := by
  have hh : fiberDiff B d (fiberSection B d (fiberDiff B d f) - f) = 0 := by
    rw [map_sub, fiberDiff_section, sub_self]
  have he := hF _ hh
  rw [map_sub, map_sub, sub_eq_zero] at he
  exact he

theorem quotient_dual_intertwine
    (J : FullFiber C e →+ FullFiber B d)
    (hJ : ∀ z, fiberDiff C e z = 0 → fiberDiff B d (J z) = 0)
    (hJ₀ : ∀ z, z ∈ fiberZeroSum C e → J z ∈ fiberZeroSum B d)
    (y : QuotFiber C e) :
    quotientFiberMap C B e d J (zeroSumCoord C e y) =
      zeroSumCoord B d (dualFiberMap B C d e J y) := by
  change quotientFiberMap C B e d J (fiberDiff C e (dualLiftHom C e y)) =
    fiberDiff B d (dualLiftHom B d
      (fiberRestriction B d (J (dualLiftHom C e y))))
  have hm : J (dualLiftHom C e y) ∈ fiberZeroSum B d :=
    hJ₀ _ (dualLift_mem_zeroSum C e y)
  rw [quotientFiberMap_descends C B e d J hJ]
  exact congrArg (fiberDiff B d) (dualLift_restriction B d _ hm).symm

theorem quotient_dual_adjoint [Fintype B] [Fintype C]
    (F : FullFiber B d →+ FullFiber C e)
    (J : FullFiber C e →+ FullFiber B d)
    (hAdj : ∀ f g, (∑ x : C × Fin (e+1), F f x * g x) =
      ∑ x : B × Fin (d+1), f x * J g x)
    (hJ₀ : ∀ z, z ∈ fiberZeroSum C e → J z ∈ fiberZeroSum B d)
    (x : QuotFiber B d) (y : QuotFiber C e) :
    (∑ i : C × Fin e, quotientFiberMap B C d e F x i * y i) =
      ∑ i : B × Fin d, x i * dualFiberMap B C d e J y i := by
  change (∑ i : C × Fin e, fiberDiff C e (F (fiberSection B d x)) i * y i) =
    ∑ i : B × Fin d, x i * fiberRestriction B d (J (dualLiftHom C e y)) i
  rw [← dualPairing C e, hAdj]
  have hj : dualLiftHom B d (fiberRestriction B d (J (dualLiftHom C e y))) =
      J (dualLiftHom C e y) :=
    dualLift_restriction B d _ (hJ₀ _ (dualLift_mem_zeroSum C e y))
  have he := dualPairing B d (fiberSection B d x)
      (fiberRestriction B d (J (dualLiftHom C e y)))
  change (∑ i : B × Fin (d+1), fiberSection B d x i *
    dualLiftHom B d (fiberRestriction B d (J (dualLiftHom C e y))) i) = _ at he
  rw [hj, fiberDiff_section] at he
  exact he

end BurnsideRankTwo
