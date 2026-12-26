module

public import Mathlib

@[expose] public section

namespace BurnsideRankTwo

variable {A B V : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup V]

def periodicFunctions (q : A →+ B) : AddSubgroup (A → V) where
  carrier := {f | ∀ a t : A, q t = 0 → f (a+t) = f a}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    change ∀ a t : A, q t = 0 → f (a+t) = f a at hf
    change ∀ a t : A, q t = 0 → g (a+t) = g a at hg
    intro a t ht
    change f (a+t) + g (a+t) = f a + g a
    rw [hf a t ht, hg a t ht]
  neg_mem' := by
    intro f hf
    change ∀ a t : A, q t = 0 → f (a+t) = f a at hf
    intro a t ht
    change -f (a+t) = -f a
    rw [hf a t ht]

def periodicPullback (q : A →+ B) : (B → V) →+ (A → V) where
  toFun f := fun a => f (q a)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem pullback_injective (q : A →+ B) (hq : Function.Surjective q) :
    Function.Injective (periodicPullback (V := V) q) := by
  intro f g he
  funext b
  obtain ⟨a, rfl⟩ := hq b
  exact congrFun he a

theorem equal_on_fibers (q : A →+ B) (f : A → V) (h : f ∈ periodicFunctions q)
    (a b : A) (hab : q a = q b) :
    f a = f b := by
  change ∀ a t : A, q t = 0 → f (a+t) = f a at h
  have hba : q (b-a) = 0 := by rw [map_sub, hab, sub_self]
  have hh := h a (b-a) hba
  have he : a + (b-a) = b := by abel
  rw [he] at hh
  exact hh.symm

theorem pullback_range (q : A →+ B) (hq : Function.Surjective q) :
    (periodicPullback (V := V) q).range = periodicFunctions q := by
  classical
  ext f
  constructor
  · rintro ⟨g,rfl⟩
    intro a t ht
    change g (q (a+t)) = g (q a)
    rw [map_add, ht, add_zero]
  · intro h
    let g : B → V := fun b => f (Classical.choose (hq b))
    refine ⟨g, ?_⟩
    funext a
    change f (Classical.choose (hq (q a))) = f a
    exact equal_on_fibers q f h _ _ (Classical.choose_spec (hq (q a)))

theorem pullback_index (q : A →+ B) (hq : Function.Surjective q)
    (S : AddSubgroup (B → V)) :
    (S.map (periodicPullback q)).relIndex (periodicFunctions q) = S.index := by
  have htop : periodicFunctions (V := V) q =
      (⊤ : AddSubgroup (B → V)).map (periodicPullback q) := by
    rw [AddSubgroup.map_top, pullback_range q hq]
  rw [htop, AddSubgroup.relIndex_map_map_of_injective S ⊤ (pullback_injective q hq),
    AddSubgroup.relIndex_top_right]

end BurnsideRankTwo
