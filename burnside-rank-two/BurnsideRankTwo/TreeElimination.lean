module

public import BurnsideRankTwo.LatticeIndex
public import Mathlib.Tactic.Abel

@[expose] public section

namespace BurnsideRankTwo
namespace TreeElimination

variable {T U C F V : Type*}
  [AddCommGroup T] [AddCommGroup U] [AddCommGroup C] [AddCommGroup F] [AddCommGroup V]

/-- After partitioning edges into tree edges, distinguished wrap edges and
the remaining edges, eliminate the tree boundary and redirect each remaining
wrap to its distinguished wrap. All maps are integral. -/
def coordinates (A : T ≃+ U) (B : C × F →+ U) (alpha : F →+ C) :
    (T × C × F) ≃+ (U × C × F) where
  toFun x := (A x.1+B x.2, x.2.1+alpha x.2.2, x.2.2)
  invFun x := (A.symm (x.1-B (x.2.1-alpha x.2.2,x.2.2)),
    x.2.1-alpha x.2.2, x.2.2)
  left_inv x := by
    rcases x with ⟨t,c,f⟩
    change (A.symm (A t+B (c,f)-B (c+alpha f-alpha f,f)),c+alpha f-alpha f,f) =
      (t,c,f)
    rw [add_sub_cancel_right, add_sub_cancel_right, AddEquiv.symm_apply_apply]
  right_inv x := by
    rcases x with ⟨u,c,f⟩
    change (A (A.symm (u-B (c-alpha f,f)))+B (c-alpha f,f),c-alpha f+alpha f,f) =
      (u,c,f)
    rw [AddEquiv.apply_symm_apply, sub_add_cancel, sub_add_cancel]
  map_add' x y := by
    rcases x with ⟨t,c,f⟩
    rcases y with ⟨t',c',f'⟩
    change (A (t+t')+B ((c,f)+(c',f')),c+c'+alpha (f+f'),f+f') =
      (A t+B (c,f)+ (A t'+B (c',f')),c+alpha f+(c'+alpha f'),f+f')
    simp only [map_add]
    congr 1 <;> try abel
    congr 1 <;> abel

def boundary (A : T ≃+ U) (B : C × F →+ U) (alpha : F →+ C) (delta : C →+ V) :
    (T × C × F) →+ U × V where
  toFun x := (A x.1+B x.2, delta (x.2.1+alpha x.2.2))
  map_zero' := by simp
  map_add' x y := by
    rcases x with ⟨t,c,f⟩
    rcases y with ⟨t',c',f'⟩
    change (A (t+t')+B ((c,f)+(c',f')),delta (c+c'+alpha (f+f'))) =
      (A t+B (c,f)+(A t'+B (c',f')),delta (c+alpha f)+delta (c'+alpha f'))
    simp only [map_add]
    congr 1 <;> abel

/-- Exact integral decomposition of the cycle lattice after eliminating
tree variables. The second factor is the extra non-tree edge module. -/
def cycleEquiv (A : T ≃+ U) (B : C × F →+ U) (alpha : F →+ C) (delta : C →+ V) :
    (boundary A B alpha delta).ker ≃+ (delta.ker × F) where
  toFun x := (⟨x.val.2.1+alpha x.val.2.2,
    congrArg Prod.snd (show boundary A B alpha delta x.val = 0 from x.property)⟩,x.val.2.2)
  invFun x := ⟨(A.symm (-B (x.1.val-alpha x.2,x.2)),x.1.val-alpha x.2,x.2),by
    change (A (A.symm (-B (x.1.val-alpha x.2,x.2)))+B (x.1.val-alpha x.2,x.2),
      delta (x.1.val-alpha x.2+alpha x.2)) = (0,0)
    rw [AddEquiv.apply_symm_apply, neg_add_cancel, sub_add_cancel,
      show delta x.1.val = 0 from x.1.property]⟩
  left_inv x := by
    apply Subtype.ext
    have h : A x.val.1+B x.val.2 = 0 :=
      congrArg Prod.fst (show boundary A B alpha delta x.val = 0 from x.property)
    have ht : A.symm (-B x.val.2) = x.val.1 := by
      apply A.injective
      rw [AddEquiv.apply_symm_apply]
      exact (eq_neg_of_add_eq_zero_left h).symm
    change (A.symm (-B (x.val.2.1+alpha x.val.2.2-alpha x.val.2.2,x.val.2.2)),
      x.val.2.1+alpha x.val.2.2-alpha x.val.2.2,x.val.2.2) = x.val
    rw [add_sub_cancel_right, ht]
  right_inv x := by
    rcases x with ⟨c,f⟩
    apply Prod.ext
    · apply Subtype.ext
      change c.val-alpha f+alpha f = c.val
      exact sub_add_cancel _ _
    · rfl
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext
      change x.val.2.1+y.val.2.1+alpha (x.val.2.2+y.val.2.2) =
        x.val.2.1+alpha x.val.2.2+(y.val.2.1+alpha y.val.2.2)
      rw [map_add]
      abel
    · rfl

/-- The basis change preserves coefficient subgroups if its elementary
components preserve them in both directions. Applied with coefficients
in a group-ring ideal, each hypothesis follows from linearity. -/
theorem coordinates_preserve
    (A : T ≃+ U) (B : C × F →+ U) (alpha : F →+ C)
    (Iₜ : AddSubgroup T) (Iᵤ : AddSubgroup U)
    (I꜀ : AddSubgroup C) (Iբ : AddSubgroup F)
    (hA : ∀ t, t ∈ Iₜ ↔ A t ∈ Iᵤ)
    (hB : ∀ c f, c ∈ I꜀ → f ∈ Iբ → B (c,f) ∈ Iᵤ)
    (hAlpha : ∀ f, f ∈ Iբ → alpha f ∈ I꜀)
    (x : T × C × F) :
    x ∈ Iₜ.prod (I꜀.prod Iբ) ↔
      coordinates A B alpha x ∈ Iᵤ.prod (I꜀.prod Iբ) := by
  rcases x with ⟨t,c,f⟩
  change (t ∈ Iₜ ∧ c ∈ I꜀ ∧ f ∈ Iբ) ↔
    (A t+B (c,f) ∈ Iᵤ ∧ c+alpha f ∈ I꜀ ∧ f ∈ Iբ)
  constructor
  · rintro ⟨ht,hc,hf⟩
    exact ⟨Iᵤ.add_mem ((hA t).1 ht) (hB c f hc hf),
      I꜀.add_mem hc (hAlpha f hf),hf⟩
  · rintro ⟨ht,hc,hf⟩
    have hc' : c ∈ I꜀ := by
      simpa using I꜀.sub_mem hc (hAlpha f hf)
    have ht' : A t ∈ Iᵤ := by
      simpa using Iᵤ.sub_mem ht (hB c f hc' hf)
    exact ⟨(hA t).2 ht',hc',hf⟩

/-- The exact lattice intersection with coefficient ideals in the cycle
module, expressed through the integral cycle coordinates. -/
theorem cycleEquiv_preserve
    (A : T ≃+ U) (B : C × F →+ U) (alpha : F →+ C) (delta : C →+ V)
    (Iₜ : AddSubgroup T) (Iᵤ : AddSubgroup U)
    (I꜀ : AddSubgroup C) (Iբ : AddSubgroup F)
    (hA : ∀ t, t ∈ Iₜ ↔ A t ∈ Iᵤ)
    (hB : ∀ c f, c ∈ I꜀ → f ∈ Iբ → B (c,f) ∈ Iᵤ)
    (hAlpha : ∀ f, f ∈ Iբ → alpha f ∈ I꜀)
    (x : (boundary A B alpha delta).ker) :
    x.val ∈ Iₜ.prod (I꜀.prod Iբ) ↔
      (cycleEquiv A B alpha delta x).1.val ∈ I꜀ ∧
        (cycleEquiv A B alpha delta x).2 ∈ Iբ := by
  have he := coordinates_preserve A B alpha Iₜ Iᵤ I꜀ Iբ hA hB hAlpha x.val
  rw [he]
  have h : A x.val.1+B x.val.2 = 0 :=
    congrArg Prod.fst (show boundary A B alpha delta x.val = 0 from x.property)
  change (A x.val.1+B x.val.2 ∈ Iᵤ ∧
    x.val.2.1+alpha x.val.2.2 ∈ I꜀ ∧ x.val.2.2 ∈ Iբ) ↔
      x.val.2.1+alpha x.val.2.2 ∈ I꜀ ∧ x.val.2.2 ∈ Iբ
  rw [h]
  simp

end TreeElimination
end BurnsideRankTwo
