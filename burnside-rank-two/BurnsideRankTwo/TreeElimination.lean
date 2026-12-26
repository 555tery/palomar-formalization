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
    (IT : AddSubgroup T) (IU : AddSubgroup U)
    (IC : AddSubgroup C) (IF : AddSubgroup F)
    (hA : ∀ t, t ∈ IT ↔ A t ∈ IU)
    (hB : ∀ c f, c ∈ IC → f ∈ IF → B (c,f) ∈ IU)
    (hAlpha : ∀ f, f ∈ IF → alpha f ∈ IC)
    (x : T × C × F) :
    x ∈ IT.prod (IC.prod IF) ↔
      coordinates A B alpha x ∈ IU.prod (IC.prod IF) := by
  rcases x with ⟨t,c,f⟩
  change (t ∈ IT ∧ c ∈ IC ∧ f ∈ IF) ↔
    (A t+B (c,f) ∈ IU ∧ c+alpha f ∈ IC ∧ f ∈ IF)
  constructor
  · rintro ⟨ht,hc,hf⟩
    exact ⟨IU.add_mem ((hA t).1 ht) (hB c f hc hf),
      IC.add_mem hc (hAlpha f hf),hf⟩
  · rintro ⟨ht,hc,hf⟩
    have hc' : c ∈ IC := by
      simpa using IC.sub_mem hc (hAlpha f hf)
    have ht' : A t ∈ IU := by
      simpa using IU.sub_mem ht (hB c f hc' hf)
    exact ⟨(hA t).2 ht',hc',hf⟩

/-- The exact lattice intersection with coefficient ideals in the cycle
module, expressed through the integral cycle coordinates. -/
theorem cycleEquiv_preserve
    (A : T ≃+ U) (B : C × F →+ U) (alpha : F →+ C) (delta : C →+ V)
    (IT : AddSubgroup T) (IU : AddSubgroup U)
    (IC : AddSubgroup C) (IF : AddSubgroup F)
    (hA : ∀ t, t ∈ IT ↔ A t ∈ IU)
    (hB : ∀ c f, c ∈ IC → f ∈ IF → B (c,f) ∈ IU)
    (hAlpha : ∀ f, f ∈ IF → alpha f ∈ IC)
    (x : (boundary A B alpha delta).ker) :
    x.val ∈ IT.prod (IC.prod IF) ↔
      (cycleEquiv A B alpha delta x).1.val ∈ IC ∧
        (cycleEquiv A B alpha delta x).2 ∈ IF := by
  have he := coordinates_preserve A B alpha IT IU IC IF hA hB hAlpha x.val
  rw [he]
  have h : A x.val.1+B x.val.2 = 0 :=
    congrArg Prod.fst (show boundary A B alpha delta x.val = 0 from x.property)
  change (A x.val.1+B x.val.2 ∈ IU ∧
    x.val.2.1+alpha x.val.2.2 ∈ IC ∧ x.val.2.2 ∈ IF) ↔
      x.val.2.1+alpha x.val.2.2 ∈ IC ∧ x.val.2.2 ∈ IF
  rw [h]
  simp

end TreeElimination
end BurnsideRankTwo
