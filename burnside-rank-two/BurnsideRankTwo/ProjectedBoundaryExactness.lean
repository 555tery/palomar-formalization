module

public import BurnsideRankTwo.LatticeIndex
public import Mathlib

@[expose] public section

namespace BurnsideRankTwo

variable {A B E V E' V' El Vl : Type*}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup E] [AddCommGroup V]
  [AddCommGroup E'] [AddCommGroup V'] [AddCommGroup El] [AddCommGroup Vl]

def quotientProjection (f : A →+ B) (P : AddSubgroup A) (h : P ≤ f.ker) : A ⧸ P →+ B :=
  QuotientAddGroup.lift P f h

theorem quotientProjection_injective (f : A →+ B) (P : AddSubgroup A) (he : f.ker=P) :
    Function.Injective (quotientProjection f P (by rw [he])) := by
  intro x y hxy
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective P x
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective P y
  change f a=f b at hxy
  have hk : a-b ∈ f.ker := by
    change f (a-b)=0
    rw [map_sub,hxy,sub_self]
  rw [he,← QuotientAddGroup.ker_mk' P] at hk
  change QuotientAddGroup.mk' P (a-b)=0 at hk
  rw [map_sub] at hk
  exact sub_eq_zero.mp hk

theorem quotientProjection_range (f : A →+ B) (P : AddSubgroup A) (h : P ≤ f.ker) :
    (quotientProjection f P h).range=f.range := by
  ext b
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective P x
    exact ⟨a,rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨QuotientAddGroup.mk' P a,rfl⟩

def pairedProjection (f : A →+ B) : (A×A) →+ (B×B) where
  toFun x := (f x.1,f x.2)
  map_zero' := by simp
  map_add' x y := by
    apply Prod.ext <;> simp

theorem pairedProjection_range (f : A →+ B) :
    (pairedProjection f).range=f.range.prod f.range := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨⟨x.1,rfl⟩,⟨x.2,rfl⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨y',hy⟩⟩
    exact ⟨(x,y'),Prod.ext hx hy⟩

theorem pairedProjection_ker (f : A →+ B) :
    (pairedProjection f).ker=f.ker.prod f.ker := by
  ext x
  constructor
  · intro hx
    have he : (f x.1,f x.2)=(0,0) := hx
    exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
  · rintro ⟨hx,hy⟩
    exact Prod.ext hx hy

theorem projected_boundary_image (f : E →+ E') (g : V →+ V')
    (d : E →+ V) (d' : E' →+ V') (hcomm : d'.comp f=g.comp d) :
    f.range.map d'=d.range.map g := by
  ext z
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨d x,⟨x,rfl⟩,(congrArg (fun h : E →+ V' => h x) hcomm).symm⟩
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨f x,⟨x,rfl⟩,congrArg (fun h : E →+ V' => h x) hcomm⟩

theorem projected_kernel_exact (f : E →+ E') (g : V →+ V')
    (d : E →+ V) (d' : E' →+ V') (hcomm : d'.comp f=g.comp d)
    (hcorr : d.range ⊓ g.ker ≤ f.ker.map d) :
    d.ker.map f=f.range ⊓ d'.ker := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨⟨x,rfl⟩,?_⟩
    change d' (f x)=0
    have he : d' (f x)=g (d x) := congrArg (fun h : E →+ V' => h x) hcomm
    rw [he,show d x=0 from hx,map_zero]
  · intro hz
    obtain ⟨x,rfl⟩ := hz.1
    have hx : d x ∈ d.range ⊓ g.ker := by
      refine ⟨⟨x,rfl⟩,?_⟩
      change g (d x)=0
      have he : d' (f x)=g (d x) := congrArg (fun h : E →+ V' => h x) hcomm
      rw [← he]
      exact hz.2
    obtain ⟨y,hy,he⟩ := hcorr hx
    refine ⟨x-y,?_,?_⟩
    · change d (x-y)=0
      rw [map_sub,he,sub_self]
    · rw [map_sub,show f y=0 from hy,sub_zero]

theorem periodic_boundary_lifts (f : E →+ E') (g : V →+ V')
    (d : E →+ V) (dl : El →+ Vl) (pullE : El →+ E) (pullV : Vl →+ V)
    (aug : V →+ ℤ) (augl : Vl →+ ℤ) (w : ℤ) (hw : w≠0)
    (hperE : f.ker=pullE.range) (hperV : g.ker=pullV.range)
    (hd : d.range=aug.ker) (hdl : dl.range=augl.ker)
    (haug : ∀ a : Vl, aug (pullV a)=w*augl a)
    (hcomm : d.comp pullE=pullV.comp dl) :
    d.range ⊓ g.ker ≤ f.ker.map d := by
  intro x hx
  have hp : x ∈ pullV.range := hperV ▸ hx.2
  obtain ⟨a,rfl⟩ := hp
  have ha : augl a=0 := by
    have h : pullV a ∈ aug.ker := hd ▸ hx.1
    change aug (pullV a)=0 at h
    rw [haug] at h
    exact (mul_eq_zero.mp h).resolve_left hw
  have ha' : a ∈ dl.range := hdl.symm ▸ (show a∈augl.ker from ha)
  obtain ⟨b,hb⟩ := ha'
  refine ⟨pullE b,?_,?_⟩
  · rw [hperE]
    exact ⟨b,rfl⟩
  · have he : d (pullE b)=pullV (dl b) := congrArg (fun h : El →+ V => h b) hcomm
    rw [he,hb]

theorem projected_augmentation_relIndex (f : A →+ B) (aug : A →+ ℤ)
    (haug : Function.Surjective aug) :
    (aug.ker.map f).relIndex f.range=(f.ker.map aug).index := by
  have htop : (⊤ : AddSubgroup A).map f=f.range := by rw [AddSubgroup.map_top]
  rw [← htop,AddSubgroup.relIndex_map_map,top_sup_eq,AddSubgroup.relIndex_top_right]
  rw [AddSubgroup.index_map,aug.range_eq_top_of_surjective haug,AddSubgroup.index_top,mul_one,sup_comm]

#print axioms quotientProjection_injective
#print axioms projected_kernel_exact
#print axioms periodic_boundary_lifts
#print axioms projected_augmentation_relIndex

end BurnsideRankTwo
