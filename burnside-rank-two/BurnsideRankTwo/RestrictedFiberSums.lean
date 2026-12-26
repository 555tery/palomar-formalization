module

public import BurnsideRankTwo.CosetProjection
public import BurnsideRankTwo.ReductionFibers

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable {A C A₀ C₀ : Type*} [Fintype A] [Fintype C]
  [Fintype A₀] [Fintype C₀]

theorem pushAlong_eq_fiber_sum (q : A → C) (f : A → ℤ) (b : C)
    [Fintype {a // q a=b}] :
    pushAlong q f b = ∑ a : {a // q a=b}, f a.val := by
  classical
  change (∑ a : A, if q a=b then f a else 0) = _
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

def restrictFiberMap (r : A → A₀) (s : C → C₀) (q : A → C) (q₀ : A₀ → C₀)
    (hcomm : ∀ a, s (q a)=q₀ (r a)) (b : A₀) :
    {a // r a=b} → {c // s c=q₀ b} :=
  fun a => ⟨q a.val, by rw [hcomm,a.property]⟩

theorem restrictFiberMap_card
    (r : A → A₀) (s : C → C₀) (q : A → C) (q₀ : A₀ → C₀)
    (hcomm : ∀ a, s (q a)=q₀ (r a)) (b : A₀) (c : {c // s c=q₀ b}) :
    Nat.card {a // restrictFiberMap r s q q₀ hcomm b a = c} =
      Nat.card {a : A // r a=b ∧ q a=c.val} := by
  let e : {a // restrictFiberMap r s q q₀ hcomm b a = c} ≃
      {a : A // r a=b ∧ q a=c.val} :=
    { toFun := fun a => ⟨a.val.val, a.val.property, congrArg Subtype.val a.property⟩
      invFun := fun a => ⟨⟨a.val,a.property.1⟩,Subtype.ext a.property.2⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  exact Nat.card_congr e

theorem pushAlong_comp_fiberwise
    (r : A → A₀) (s : C → C₀) (q : A → C) (q₀ : A₀ → C₀)
    (hcomm : ∀ a, s (q a)=q₀ (r a)) (m : ℕ)
    (hcard : ∀ b : A₀, ∀ c : C, s c=q₀ b →
      Nat.card {a : A // r a=b ∧ q a=c} = m)
    (g : C → ℤ) (b : A₀) :
    pushAlong r (fun a => g (q a)) b =
      (m : ℤ) * pushAlong s g (q₀ b) := by
  classical
  let u := restrictFiberMap r s q q₀ hcomm b
  rw [pushAlong_eq_fiber_sum,pushAlong_eq_fiber_sum]
  have hc : ∀ c : {c // s c=q₀ b}, Nat.card {a // u a=c} = m := by
    intro c
    exact (restrictFiberMap_card r s q q₀ hcomm b c).trans (hcard b c.val c.property)
  exact sum_uniform_fibers u m hc (fun c => g c.val)

theorem pullAll_zero_fiberwise {ι : Type*} [Fintype ι]
    (r : A → A₀) (s : C → C₀) (q : ι → A → C) (q₀ : ι → A₀ → C₀)
    (hcomm : ∀ i a, s (q i a)=q₀ i (r a))
    (m : ℕ)
    (hcard : ∀ i b c, s c=q₀ i b → Nat.card {a : A // r a=b ∧ q i a=c} = m)
    (g : ι × C → ℤ)
    (hg : ∀ i c, pushAlong s (fun a => g (i,a)) c = 0) :
    pushAlong r (pullAll q g) = 0 := by
  classical
  funext b
  let G (i : ι) : A → ℤ := fun a => g (i,q i a)
  have he : pullAll q g = ∑ i : ι, G i := by
    funext a
    simp [pullAll,G,Finset.sum_apply]
  rw [he,map_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  change pushAlong r (fun a => g (i,q i a)) b = _
  rw [pushAlong_comp_fiberwise r s (q i) (q₀ i) (hcomm i) m (hcard i) (fun c => g (i,c)) b,hg,mul_zero]

end BurnsideRankTwo
