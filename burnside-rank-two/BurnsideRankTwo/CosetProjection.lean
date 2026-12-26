module

public import BurnsideRankTwo.AverageDetection
public import BurnsideRankTwo.PrimitiveSpan

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable {A C : Type*} [Fintype A] [Fintype C]

noncomputable def pushAlong (q : A → C) : (A → ℤ) →+ (C → ℤ) where
  toFun f c := by
    classical
    exact ∑ a : A, if q a = c then f a else 0
  map_zero' := by
    classical
    funext c
    simp
  map_add' f g := by
    classical
    funext c
    change (∑ a : A, if q a = c then f a + g a else 0) =
      (∑ a : A, if q a=c then f a else 0) + (∑ a : A, if q a=c then g a else 0)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    split <;> simp_all

noncomputable def pushAll {ι : Type*} [Fintype ι] (q : ι → A → C) :
    (A → ℤ) →+ (ι × C → ℤ) where
  toFun f x := pushAlong (q x.1) f x.2
  map_zero' := by
    funext x
    exact congrFun (map_zero (pushAlong (q x.1))) x.2
  map_add' f g := by
    funext x
    exact congrFun (map_add (pushAlong (q x.1)) f g) x.2

noncomputable def pullAll {ι : Type*} [Fintype ι] (q : ι → A → C) :
    (ι × C → ℤ) →+ (A → ℤ) where
  toFun g a := ∑ i : ι, g (i,q i a)
  map_zero' := by funext a; simp
  map_add' f g := by funext a; simp [Finset.sum_add_distrib]

theorem pushAlong_adjoint (q : A → C) (f : A → ℤ) (g : C → ℤ) :
    (∑ c : C, pushAlong q f c * g c) = ∑ a : A, f a * g (q a) := by
  classical
  simp only [pushAlong, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.sum_mul,
    ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp

theorem pushPull_adjoint {ι : Type*} [Fintype ι] (q : ι → A → C)
    (f : A → ℤ) (g : ι × C → ℤ) :
    (∑ c : ι × C, pushAll q f c * g c) = ∑ a : A, f a * pullAll q g a := by
  classical
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i : ι, ∑ a : A, f a * g (i,q i a) := by
      apply Finset.sum_congr rfl
      intro i _
      exact pushAlong_adjoint (q i) f (fun c => g (i,c))
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      change _ = f a * ∑ i : ι, g (i,q i a)
      rw [Finset.mul_sum]

section Groups

variable [AddCommGroup A] [AddCommGroup C]

theorem pushAlong_average (q : A →+ C) (f : A → ℤ) (a : A) :
    pushAlong q f (q a) = subgroupAverage q.ker f a := by
  classical
  letI : Fintype q.ker := Fintype.ofFinite _
  unfold pushAlong subgroupAverage
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun (t : q.ker) _ => a+t.val) ?_ ?_ ?_ ?_
  · intro t _
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [map_add, show q t.val = 0 from t.property, add_zero]
  · intro x _ y _ hxy
    exact Subtype.ext (add_left_cancel hxy)
  · intro x hx
    have hh := (Finset.mem_filter.1 hx).2
    have ht : x-a ∈ q.ker := by
      change q (x-a) = 0
      rw [map_sub,hh,sub_self]
    exact ⟨⟨x-a,ht⟩, Finset.mem_univ _, by change a + (x-a) = x; abel⟩
  · intros
    rfl

theorem pullInvariant (q : A →+ C) (g : C → ℤ) :
    InvariantUnder q.ker (fun a => g (q a)) := by
  intro a t ht
  change g (q (a+t)) = g (q a)
  rw [map_add, show q t = 0 from ht, add_zero]

theorem pushAlong_own (q : A →+ C) (hq : Function.Surjective q) (g : C → ℤ)
    (c : C) :
    pushAlong q (fun a => g (q a)) c = (Nat.card q.ker : ℤ) * g c := by
  obtain ⟨a,rfl⟩ := hq c
  rw [pushAlong_average, average_fixed q.ker _ (pullInvariant q g)]

variable {A₀ C₀ : Type*} [AddCommGroup A₀] [AddCommGroup C₀]

theorem pushAlong_cross_periodic
    (r : A →+ A₀) (s : C →+ C₀) (q t : A →+ C)
    (hq : Function.Surjective q)
    (hlift : ∀ v ∈ s.ker, ∃ u ∈ r.ker, q u = v)
    (hcross : r.ker ≤ q.ker ⊔ t.ker) (g : C → ℤ) :
    InvariantUnder s.ker (pushAlong q (fun a => g (t a))) := by
  intro c v hv
  obtain ⟨a,rfl⟩ := hq c
  obtain ⟨u,hu,rfl⟩ := hlift v hv
  rw [← map_add, pushAlong_average, pushAlong_average]
  exact average_invariant_sup q.ker t.ker _ (pullInvariant t g) _ _ (hcross hu)

theorem pushAll_pullAll_periodic_component {ι : Type*} [Fintype ι]
    (r : A →+ A₀) (s : C →+ C₀) (q : ι → A →+ C)
    (hq : ∀ i, Function.Surjective (q i))
    (hlift : ∀ i v, v ∈ s.ker → ∃ u ∈ r.ker, q i u = v)
    (hcross : ∀ i j, i ≠ j → r.ker ≤ (q i).ker ⊔ (q j).ker)
    (n : ℕ) (hcard : ∀ i, Nat.card (q i).ker = n)
    (g : ι × C → ℤ) (i : ι) :
    InvariantUnder s.ker
      (fun c => pushAll (fun i a => q i a) (pullAll (fun i a => q i a) g) (i,c) -
        (n : ℤ) * g (i,c)) := by
  classical
  let G (j : ι) : A → ℤ := fun a => g (j,q j a)
  have he (c : C) :
      pushAll (fun i a => q i a) (pullAll (fun i a => q i a) g) (i,c) -
        (n : ℤ) * g (i,c) =
        ∑ j ∈ Finset.univ.erase i, pushAlong (q i) (G j) c := by
    change pushAlong (q i) (fun a => ∑ j : ι, G j a) c - _ = _
    have hf : (fun a => ∑ j : ι, G j a) = ∑ j : ι, G j := by
      funext a
      simp only [Finset.sum_apply]
    rw [hf,map_sum]
    simp only [Finset.sum_apply]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have hh := pushAlong_own (q i) (hq i) (fun c => g (i,c)) c
    change pushAlong (q i) (G i) c = _ at hh
    rw [hh,hcard]
    ring
  intro c v hv
  change pushAll (fun i a => q i a) (pullAll (fun i a => q i a) g) (i,c+v) -
      (n : ℤ) * g (i,c+v) =
    pushAll (fun i a => q i a) (pullAll (fun i a => q i a) g) (i,c) -
      (n : ℤ) * g (i,c)
  rw [he,he]
  apply Finset.sum_congr rfl
  intro j hj
  exact pushAlong_cross_periodic r s (q i) (q j) (hq i) (hlift i)
    (hcross i j (Finset.mem_erase.1 hj).1.symm) (fun c => g (j,c)) c v hv

theorem pullAll_pushAll_trace {ι : Type*} [Fintype ι]
    (r : A →+ A₀) (q : ι → A →+ C) (n : ℤ)
    (correction : A → ℤ) (hc : InvariantUnder r.ker correction)
    (htrace : (∑ i : ι, subgroupIndicator ((q i).ker)) =
      n • subgroupIndicator (⊥ : AddSubgroup A) + correction)
    (f : A → ℤ) :
    InvariantUnder r.ker
      (fun a => pullAll (fun i a => q i a) (pushAll (fun i a => q i a) f) a - n * f a) := by
  classical
  have he (a : A) :
      pullAll (fun i a => q i a) (pushAll (fun i a => q i a) f) a =
        n * f a + correlationSum f correction a := by
    calc
      _ = ∑ i : ι, subgroupAverage (q i).ker f a := by
        apply Finset.sum_congr rfl
        intro i _
        exact pushAlong_average (q i) f a
      _ = correlationSum f (∑ i : ι, subgroupIndicator (q i).ker) a := by
        rw [correlation_sum]
        apply Finset.sum_congr rfl
        intro i _
        exact (correlation_indicator _ f a).symm
      _ = _ := by rw [htrace,correlation_add,correlation_smul,correlation_delta]
  intro a v hv
  change pullAll (fun i a => q i a) (pushAll (fun i a => q i a) f) (a+v) - n*f (a+v) =
    pullAll (fun i a => q i a) (pushAll (fun i a => q i a) f) a - n*f a
  rw [he,he]
  have hh := correlation_invariant r.ker f correction hc a v hv
  linarith

end Groups

end BurnsideRankTwo
