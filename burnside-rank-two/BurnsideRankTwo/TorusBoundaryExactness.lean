module

public import BurnsideRankTwo.ProjectedBoundaryExactness
public import BurnsideRankTwo.CyclicQuotient

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

def topAugmentation (A : Type*) [Fintype A] : (A → ℤ) →+ ℤ where
  toFun f := ∑ x : A, f x
  map_zero' := by simp
  map_add' f g := by simp [Finset.sum_add_distrib]

theorem topAugmentation_surjective (A : Type*) [AddCommGroup A] [Fintype A] :
    Function.Surjective (topAugmentation A) := by
  classical
  intro z
  exact ⟨fun a => if a=0 then z else 0,by simp [topAugmentation]⟩

theorem topAugmentation_pullback_uniform [Fintype A] [Fintype B]
    (q : A →+ B) (s : ℕ)
    (hfiber : ∀ b : B, Nat.card {a : A // q a=b}=s) (f : B → ℤ) :
    topAugmentation A (periodicPullback q f)=(s : ℤ)*topAugmentation B f := by
  classical
  change (∑ a : A, f (q a))=(s : ℤ)*∑ b : B, f b
  rw [← Fintype.sum_fiberwise' q f,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,hfiber b,nsmul_eq_mul]

theorem topPeriodic_augmentation_image_uniform [Fintype A] [Fintype B]
    (q : A →+ B) (hq : Function.Surjective q) (s : ℕ)
    (hfiber : ∀ b : B, Nat.card {a : A // q a=b}=s) :
    (periodicFunctions q).map (topAugmentation A)=AddSubgroup.zmultiples (s : ℤ) := by
  ext z
  constructor
  · rintro ⟨f,hf,rfl⟩
    rw [← pullback_range q hq] at hf
    obtain ⟨g,rfl⟩ := hf
    rw [topAugmentation_pullback_uniform q s hfiber,Int.mem_zmultiples_iff]
    exact dvd_mul_right _ _
  · intro hz
    rw [Int.mem_zmultiples_iff] at hz
    obtain ⟨a,rfl⟩ := hz
    obtain ⟨g,hg⟩ := topAugmentation_surjective B a
    refine ⟨periodicPullback q g,?_,?_⟩
    · rw [← pullback_range q hq]
      exact ⟨g,rfl⟩
    · rw [topAugmentation_pullback_uniform q s hfiber,hg]

theorem projected_augmentation_index_uniform [Fintype A] [Fintype B]
    (proj : (A → ℤ) →+ C) (q : A →+ B) (hq : Function.Surjective q) (s : ℕ)
    (hfiber : ∀ b : B, Nat.card {a : A // q a=b}=s)
    (hker : proj.ker=periodicFunctions q) :
    ((topAugmentation A).ker.map proj).relIndex proj.range=s := by
  rw [projected_augmentation_relIndex proj (topAugmentation A) (topAugmentation_surjective A),
    hker,topPeriodic_augmentation_image_uniform q hq s hfiber,
    Int.index_zmultiples,Int.natAbs_natCast]

theorem pairedProjection_surjective (q : A →+ B) (hq : Function.Surjective q) :
    Function.Surjective (pairedProjection q) := by
  intro z
  obtain ⟨a,ha⟩ := hq z.1
  obtain ⟨b,hb⟩ := hq z.2
  exact ⟨(a,b),Prod.ext ha hb⟩

theorem pairedProjection_fiber_card (q : A →+ B) (p : ℕ)
    (hfiber : ∀ b : B, Nat.card {a : A // q a=b}=p) (z : B×B) :
    Nat.card {a : A×A // pairedProjection q a=z}=p^2 := by
  let e : {a : A×A // pairedProjection q a=z} ≃
      ({a : A // q a=z.1} × {a : A // q a=z.2}) :=
    { toFun := fun a => (⟨a.val.1,congrArg Prod.fst a.property⟩,⟨a.val.2,congrArg Prod.snd a.property⟩)
      invFun := fun a => ⟨(a.1.val,a.2.val),Prod.ext a.1.property a.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_prod,hfiber,hfiber,pow_two]

theorem projected_plane_augmentation_index [Fintype A] [Fintype B]
    (proj : (A×A → ℤ) →+ C) (q : A →+ B) (hq : Function.Surjective q) (p : ℕ)
    (hfiber : ∀ b : B, Nat.card {a : A // q a=b}=p)
    (hker : proj.ker=periodicFunctions (pairedProjection q)) :
    ((topAugmentation (A×A)).ker.map proj).relIndex proj.range=p^2 :=
  projected_augmentation_index_uniform proj (pairedProjection q)
    (pairedProjection_surjective q hq) (p^2)
    (pairedProjection_fiber_card q p hfiber) hker

def torusForwardBoundary (n : ℕ) :
    (((ZMod n × ZMod n) → ℤ) × ((ZMod n × ZMod n) → ℤ)) →+
      ((ZMod n × ZMod n) → ℤ) where
  toFun z x := z.1 (x.1+1,x.2)-z.1 x + (z.2 (x.1,x.2+1)-z.2 x)
  map_zero' := by funext x; simp
  map_add' f g := by
    funext x
    change ((f.1 (x.1+1,x.2)+g.1 (x.1+1,x.2))-(f.1 x+g.1 x))+
      ((f.2 (x.1,x.2+1)+g.2 (x.1,x.2+1))-(f.2 x+g.2 x))=
      (f.1 (x.1+1,x.2)-f.1 x+(f.2 (x.1,x.2+1)-f.2 x))+
      (g.1 (x.1+1,x.2)-g.1 x+(g.2 (x.1,x.2+1)-g.2 x))
    ring

theorem torusForwardBoundary_aug_zero (n : ℕ) [NeZero n]
    (z : ((ZMod n × ZMod n) → ℤ) × ((ZMod n × ZMod n) → ℤ)) :
    topAugmentation (ZMod n × ZMod n) (torusForwardBoundary n z)=0 := by
  classical
  change (∑ x : ZMod n × ZMod n, (z.1 (x.1+1,x.2)-z.1 x+
      (z.2 (x.1,x.2+1)-z.2 x)))=0
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  have h1 : (∑ x : ZMod n × ZMod n, z.1 (x.1+1,x.2))=∑ x : ZMod n × ZMod n, z.1 x := by
    exact Fintype.sum_equiv (Equiv.addRight ((1,0) : ZMod n × ZMod n)) _ _ (by
      intro x
      have he : (x.1+1,x.2)=x+((1,0) : ZMod n×ZMod n) := by
        apply Prod.ext
        · rfl
        · change x.2=x.2+0
          rw [add_zero]
      exact congrArg z.1 he)
  have h2 : (∑ x : ZMod n × ZMod n, z.2 (x.1,x.2+1))=∑ x : ZMod n × ZMod n, z.2 x := by
    exact Fintype.sum_equiv (Equiv.addRight ((0,1) : ZMod n × ZMod n)) _ _ (by
      intro x
      have he : (x.1,x.2+1)=x+((0,1) : ZMod n×ZMod n) := by
        apply Prod.ext
        · change x.1=x.1+0
          rw [add_zero]
        · rfl
      exact congrArg z.2 he)
  rw [h1,h2,sub_self,sub_self,zero_add]

theorem torusForwardBoundary_range (n : ℕ) [NeZero n] :
    (torusForwardBoundary n).range=(topAugmentation (ZMod n × ZMod n)).ker := by
  classical
  ext f
  constructor
  · rintro ⟨z,rfl⟩
    exact torusForwardBoundary_aug_zero n z
  · intro hf
    let r : ZMod n → ℤ := fun a => ∑ b : ZMod n, f (a,b)
    have hsum : r ∈ (cyclicAugmentation n).ker := by
      change (∑ a : ZMod n, ∑ b : ZMod n, f (a,b))=0
      rw [← Fintype.sum_prod_type]
      exact hf
    rw [← cyclicDifference_range] at hsum
    obtain ⟨g,hg⟩ := hsum
    let R : ZMod n → ZMod n → ℤ := fun a b => f (a,b)-if b=0 then r a else 0
    have hr (a : ZMod n) : R a ∈ (cyclicDifference n).range := by
      rw [cyclicDifference_range]
      change (∑ b : ZMod n, (f (a,b)-(if b=0 then r a else 0)))=0
      rw [Finset.sum_sub_distrib]
      simp [r]
    have hrr : ∀ a : ZMod n, ∃ h : ZMod n → ℤ, cyclicDifference n h=R a := hr
    choose h hh using hrr
    refine ⟨(fun z => if z.2=0 then g z.1 else 0,fun z => h z.1 z.2),?_⟩
    funext z
    obtain ⟨a,b⟩ := z
    have hg' := congrFun hg a
    have hh' := congrFun (hh a) b
    change g (a+1)-g a=r a at hg'
    change h a (b+1)-h a b=R a b at hh'
    change (if b=0 then g (a+1) else 0)-(if b=0 then g a else 0)+
      (h a (b+1)-h a b)=f (a,b)
    by_cases hz : b=0 <;> simp [hz,R] at hh' ⊢ <;> linarith

theorem torusForwardBoundary_pullback (n m : ℕ) (q : ZMod n →+ ZMod m)
    (h1 : q 1=1) :
    (torusForwardBoundary n).comp (pairedProjection (periodicPullback (pairedProjection q))) =
      (periodicPullback (pairedProjection q)).comp (torusForwardBoundary m) := by
  apply AddMonoidHom.ext
  intro z
  funext x
  change z.1 (q (x.1+1),q x.2)-z.1 (q x.1,q x.2)+
      (z.2 (q x.1,q (x.2+1))-z.2 (q x.1,q x.2)) =
    z.1 (q x.1+1,q x.2)-z.1 (q x.1,q x.2)+
      (z.2 (q x.1,q x.2+1)-z.2 (q x.1,q x.2))
  rw [map_add,map_add,h1]

#print axioms projected_plane_augmentation_index
#print axioms torusForwardBoundary_range
#print axioms torusForwardBoundary_pullback

end BurnsideRankTwo
