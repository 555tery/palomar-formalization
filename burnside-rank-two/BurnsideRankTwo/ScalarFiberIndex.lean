module

public import BurnsideRankTwo.ScalarEndoIndex
public import BurnsideRankTwo.ScalarQuotientMap

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

def coordReindex {ι κ : Type*} (r : ι ≃ κ) : (κ → ℤ) ≃ₗ[ℤ] (ι → ℤ) where
  toFun f i := f (r i)
  invFun f j := f (r.symm j)
  left_inv f := by funext i; simp
  right_inv f := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem scalarIndex_from_fiber_maps
    {B C : Type*} [Fintype B] [Fintype C]
    (d e : ℕ) (hd : 0 < d) (he : 0 < e)
    (r : B × Fin d ≃ C × Fin e)
    (F : FullFiber B d →+ FullFiber C e)
    (J : FullFiber C e →+ FullFiber B d)
    (p k a b : ℕ) (hp : p.Prime)
    (hJ : ∀ z, fiberDiff C e z = 0 → fiberDiff B d (J z) = 0)
    (hJ₀ : ∀ z, z ∈ fiberZeroSum C e → J z ∈ fiberZeroSum B d)
    (hFJ : ∀ y, quotientFiberMap B C d e F (quotientFiberMap C B e d J y) =
      ((p^k : ℕ) : ℤ) • y)
    (hAdj : ∀ f g, (∑ x : C × Fin (e+1), F f x * g x) =
      ∑ x : B × Fin (d+1), f x * J g x)
    (hU : (d+1)^Fintype.card B = p^a)
    (hV : (e+1)^Fintype.card C = p^b) :
    ∃ t : ℕ, (quotientFiberMap C B e d J).range.index = p^t ∧
      2*t+b = k*(Fintype.card B*d)+a := by
  classical
  let R := coordReindex r
  let F' : Module.End ℤ (QuotFiber B d) :=
    R.toLinearMap.comp ((quotientFiberMap B C d e F).toIntLinearMap)
  let J' : Module.End ℤ (QuotFiber B d) :=
    ((quotientFiberMap C B e d J).toIntLinearMap).comp R.symm.toLinearMap
  let U' : Module.End ℤ (QuotFiber B d) := (zeroSumCoord B d).toIntLinearMap
  let V : Module.End ℤ (QuotFiber C e) := (zeroSumCoord C e).toIntLinearMap
  let V' : Module.End ℤ (QuotFiber B d) := R.toLinearMap ∘ₗ V ∘ₗ R.symm.toLinearMap
  let D' : Module.End ℤ (QuotFiber B d) :=
    ((dualFiberMap B C d e J).toIntLinearMap).comp R.symm.toLinearMap
  have hhFJ : F'.comp J' = ((p^k : ℕ) : ℤ) • LinearMap.id := by
    apply LinearMap.ext
    intro z
    change R (quotientFiberMap B C d e F
      (quotientFiberMap C B e d J (R.symm z))) = ((p^k : ℕ) : ℤ) • z
    rw [hFJ,map_smul,LinearEquiv.apply_symm_apply]
  have hhJV : J'.comp V' = U'.comp D' := by
    apply LinearMap.ext
    intro z
    change quotientFiberMap C B e d J (R.symm (R (zeroSumCoord C e (R.symm z)))) =
      zeroSumCoord B d (dualFiberMap B C d e J (R.symm z))
    rw [LinearEquiv.symm_apply_apply]
    exact quotient_dual_intertwine B C d e J hJ hJ₀ _
  have hhAdj (f g : QuotFiber B d) : (∑ i, F' f i * g i) = ∑ j, f j * D' g j := by
    calc
      _ = ∑ j : C × Fin e,
          quotientFiberMap B C d e F f j * R.symm g j := by
        refine Fintype.sum_equiv r _ _ ?_
        intro i
        change quotientFiberMap B C d e F f (r i) * g i =
          quotientFiberMap B C d e F f (r i) * g (r.symm (r i))
        rw [Equiv.symm_apply_apply]
      _ = _ := quotient_dual_adjoint B C d e F J hAdj hJ₀ f (R.symm g)
  have hUi : Function.Injective U' := zeroSumCoord_injective B d
  have hVi₀ : Function.Injective V := zeroSumCoord_injective C e
  have hVi : Function.Injective V' := R.injective.comp (hVi₀.comp R.symm.injective)
  have hhU : U'.range.toAddSubgroup.index = p^a := by
    change (zeroSumCoord B d).range.index = _
    rw [zeroSumCoord_index B d hd, hU]
  have hhV : V'.range.toAddSubgroup.index = p^b := by
    rw [index_range_det V' hVi, show LinearMap.det V' = LinearMap.det V from
      LinearMap.det_conj V R, ← index_range_det V hVi₀]
    change (zeroSumCoord C e).range.index = _
    rw [zeroSumCoord_index C e he,hV]
  obtain ⟨t,ht,hex⟩ := scalarIndex_via_endos F' J' U' V' D' p k a b hp
    hhFJ hhJV hhAdj hhU hhV hUi hVi
  have hr : J'.range.toAddSubgroup = (quotientFiberMap C B e d J).range := by
    ext x
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨R.symm y,hy⟩
    · rintro ⟨y,hy⟩
      exact ⟨R y, by change quotientFiberMap C B e d J (R.symm (R y)) = x
                     rw [LinearEquiv.symm_apply_apply]; exact hy⟩
  refine ⟨t,hr ▸ ht,?_⟩
  simpa [Fintype.card_prod] using hex

end BurnsideRankTwo
