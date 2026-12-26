module

public import BurnsideRankTwo.TreeElimination

@[expose] public section

namespace BurnsideRankTwo
namespace ContractionAssembly

variable {E V T U C F W : Type*}
  [AddCommGroup E] [AddCommGroup V] [AddCommGroup T] [AddCommGroup U]
  [AddCommGroup C] [AddCommGroup F] [AddCommGroup W]

def treeInsert : T →+ (T × C × F) :=
  AddMonoidHom.inl _ _

def coarseInsert : C →+ (T × C × F) :=
  (AddMonoidHom.inr _ _).comp (AddMonoidHom.inl _ _)

def extraInsert : F →+ (T × C × F) :=
  (AddMonoidHom.inr _ _).comp (AddMonoidHom.inr _ _)

def restInsert : (C × F) →+ (T × C × F) :=
  AddMonoidHom.inr _ _

def restBoundary (eCoord : E ≃+ T × C × F) (vCoord : V ≃+ U × W)
    (d : E →+ V) : (C × F) →+ U :=
  (AddMonoidHom.fst _ _).comp (vCoord.toAddMonoidHom.comp
    (d.comp (eCoord.symm.toAddMonoidHom.comp restInsert)))

def extraContract (eCoord : E ≃+ T × C × F) (f : E →+ C) : F →+ C :=
  f.comp (eCoord.symm.toAddMonoidHom.comp extraInsert)

theorem contract_coordinates (eCoord : E ≃+ T × C × F) (f : E →+ C)
    (ht : ∀ t : T, f (eCoord.symm (t,0,0)) = 0)
    (hc : ∀ c : C, f (eCoord.symm (0,c,0)) = c) (x : T × C × F) :
    f (eCoord.symm x) = x.2.1+extraContract eCoord f x.2.2 := by
  rcases x with ⟨t,c,z⟩
  have he : (t,c,z) = (t,0,0)+(0,c,0)+(0,0,z) := by simp
  conv_lhs => rw [he]
  rw [map_add,map_add,map_add,map_add,ht,hc,zero_add]
  rfl

/-- Only three generator-block checks are required to put the actual
boundary in triangular form: tree incidence, zero contraction on tree
edges, and identity contraction on distinguished wrap edges. Coarse
boundary compatibility supplies the remaining boundary coordinate. -/
theorem boundary_coordinates (eCoord : E ≃+ T × C × F) (vCoord : V ≃+ U × W)
    (d : E →+ V) (delta : C →+ W) (f : E →+ C) (A : T ≃+ U)
    (hTree : ∀ t, (vCoord (d (eCoord.symm (t,0,0)))).1 = A t)
    (ht : ∀ t : T, f (eCoord.symm (t,0,0)) = 0)
    (hc : ∀ c : C, f (eCoord.symm (0,c,0)) = c)
    (hCoarse : ∀ x, (vCoord (d x)).2 = delta (f x)) (x : E) :
    vCoord (d x) =
      TreeElimination.boundary A (restBoundary eCoord vCoord d)
        (extraContract eCoord f) delta (eCoord x) := by
  apply Prod.ext
  · have he : eCoord x = ((eCoord x).1,0,0)+(0,(eCoord x).2.1,(eCoord x).2.2) := by
      rcases eCoord x with ⟨t,c,z⟩
      change (t,c,z)=(t+0,0+c,0+z)
      simp
    have hex : x = eCoord.symm ((eCoord x).1,0,0)+
        eCoord.symm (0,(eCoord x).2.1,(eCoord x).2.2) := by
      conv_lhs => rw [← eCoord.symm_apply_apply x,he,map_add]
    change (vCoord (d x)).1 = A (eCoord x).1 + restBoundary eCoord vCoord d (eCoord x).2
    conv_lhs => rw [hex,map_add,map_add]
    change (vCoord (d (eCoord.symm ((eCoord x).1,0,0)))).1 +
      (vCoord (d (eCoord.symm (0,(eCoord x).2.1,(eCoord x).2.2)))).1 = _
    rw [hTree]
    rfl
  · change (vCoord (d x)).2 =
      delta ((eCoord x).2.1+extraContract eCoord f (eCoord x).2.2)
    rw [hCoarse,← contract_coordinates eCoord f ht hc,eCoord.symm_apply_apply]

noncomputable def cycleEquiv
    (eCoord : E ≃+ T × C × F) (vCoord : V ≃+ U × W)
    (d : E →+ V) (delta : C →+ W) (f : E →+ C) (A : T ≃+ U)
    (hTree : ∀ t, (vCoord (d (eCoord.symm (t,0,0)))).1 = A t)
    (ht : ∀ t : T, f (eCoord.symm (t,0,0)) = 0)
    (hc : ∀ c : C, f (eCoord.symm (0,c,0)) = c)
    (hCoarse : ∀ x, (vCoord (d x)).2 = delta (f x)) :
    d.ker ≃+ (delta.ker × F) := by
  let boundary' := TreeElimination.boundary A (restBoundary eCoord vCoord d)
    (extraContract eCoord f) delta
  have hb (x : E) : vCoord (d x) = boundary' (eCoord x) :=
    boundary_coordinates eCoord vCoord d delta f A hTree ht hc hCoarse x
  let kerCoord : d.ker ≃+ boundary'.ker :=
    { toFun := fun x => ⟨eCoord x.val,by
        change boundary' (eCoord x.val)=0
        rw [← hb, show d x.val=0 from x.property,map_zero]⟩
      invFun := fun x => ⟨eCoord.symm x.val,by
        change d (eCoord.symm x.val)=0
        apply vCoord.injective
        rw [hb,eCoord.apply_symm_apply,show boundary' x.val=0 from x.property,map_zero]⟩
      left_inv := fun x => Subtype.ext (eCoord.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (eCoord.apply_symm_apply x.val)
      map_add' := fun x y => Subtype.ext (map_add eCoord x.val y.val) }
  exact kerCoord.trans (TreeElimination.cycleEquiv A (restBoundary eCoord vCoord d)
    (extraContract eCoord f) delta)

theorem cycleEquiv_fst
    (eCoord : E ≃+ T × C × F) (vCoord : V ≃+ U × W)
    (d : E →+ V) (delta : C →+ W) (f : E →+ C) (A : T ≃+ U)
    (hTree : ∀ t, (vCoord (d (eCoord.symm (t,0,0)))).1 = A t)
    (ht : ∀ t : T, f (eCoord.symm (t,0,0)) = 0)
    (hc : ∀ c : C, f (eCoord.symm (0,c,0)) = c)
    (hCoarse : ∀ x, (vCoord (d x)).2 = delta (f x)) (z : d.ker) :
    ((cycleEquiv eCoord vCoord d delta f A hTree ht hc hCoarse z).1).val = f z.val := by
  change (eCoord z.val).2.1+extraContract eCoord f (eCoord z.val).2.2 = _
  rw [← contract_coordinates eCoord f ht hc,eCoord.symm_apply_apply]

theorem cycleEquiv_snd
    (eCoord : E ≃+ T × C × F) (vCoord : V ≃+ U × W)
    (d : E →+ V) (delta : C →+ W) (f : E →+ C) (A : T ≃+ U)
    (hTree : ∀ t, (vCoord (d (eCoord.symm (t,0,0)))).1 = A t)
    (ht : ∀ t : T, f (eCoord.symm (t,0,0)) = 0)
    (hc : ∀ c : C, f (eCoord.symm (0,c,0)) = c)
    (hCoarse : ∀ x, (vCoord (d x)).2 = delta (f x)) (z : d.ker) :
    (cycleEquiv eCoord vCoord d delta f A hTree ht hc hCoarse z).2 = (eCoord z.val).2.2 := rfl

end ContractionAssembly
end BurnsideRankTwo
