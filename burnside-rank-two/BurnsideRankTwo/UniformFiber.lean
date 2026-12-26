module

public import BurnsideRankTwo.CosetProjection
public import BurnsideRankTwo.ScalarFiber

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable {A B : Type*} [Fintype A] [Fintype B]

noncomputable def uniformFiberEquiv (q : A → B) (d : ℕ)
    (hcard : ∀ b : B, Nat.card {a // q a = b} = d) : A ≃ B × Fin d := by
  classical
  let e (b : B) : {a // q a = b} ≃ Fin d :=
    Fintype.equivFinOfCardEq ((Nat.card_eq_fintype_card).symm.trans (hcard b))
  exact (Equiv.sigmaFiberEquiv q).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaEquivProd _ _))

theorem uniformFiberEquiv_fst (q : A → B) (d : ℕ)
    (hcard : ∀ b : B, Nat.card {a // q a = b} = d) (a : A) :
    (uniformFiberEquiv q d hcard a).1 = q a := by
  rfl

theorem uniformFiberEquiv_symm_fst (q : A → B) (d : ℕ)
    (hcard : ∀ b : B, Nat.card {a // q a = b} = d) (x : B × Fin d) :
    q ((uniformFiberEquiv q d hcard).symm x) = x.1 := by
  rw [← uniformFiberEquiv_fst q d hcard, Equiv.apply_symm_apply]

theorem uniformFiber_pushAlong (q : A → B) (d : ℕ)
    (hcard : ∀ b : B, Nat.card {a // q a = b} = d)
    (f : A → ℤ) (b : B) :
    pushAlong q f b = ∑ i : Fin d, f ((uniformFiberEquiv q d hcard).symm (b,i)) := by
  classical
  let r := uniformFiberEquiv q d hcard
  change (∑ a : A, if q a=b then f a else 0) = ∑ i : Fin d, f (r.symm (b,i))
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun i _ => r.symm (b,i)) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,uniformFiberEquiv_symm_fst q d hcard (b,i)⟩
  · intro i _ j _ h
    exact congrArg Prod.snd (r.symm.injective h)
  · intro a ha
    refine ⟨(r a).2,Finset.mem_univ _,?_⟩
    apply r.injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · exact ((Finset.mem_filter.1 ha).2).symm
    · rfl
  · intros
    rfl

theorem fiberDiff_zero_iff_constant (d : ℕ) (f : B × Fin (d+1) → ℤ) :
    fiberDiff B d f = 0 ↔ ∀ b i j, f (b,i) = f (b,j) := by
  constructor
  · intro hf b i j
    have hh (t : Fin (d+1)) : f (b,t) = f (b,Fin.last d) := by
      refine Fin.lastCases rfl (fun k => ?_) t
      have h := congrFun hf (b,k)
      exact sub_eq_zero.mp h
    exact (hh i).trans (hh j).symm
  · intro hf
    funext x
    change f (x.1,x.2.castSucc) - f (x.1,Fin.last d) = 0
    rw [hf,sub_self]

theorem uniformFiber_diff_iff (q : A → B) (d : ℕ)
    (hcard : ∀ b : B, Nat.card {a // q a = b} = d+1)
    (f : A → ℤ) :
    fiberDiff B d (fun x => f ((uniformFiberEquiv q (d+1) hcard).symm x)) = 0 ↔
      ∀ a b, q a=q b → f a=f b := by
  let r := uniformFiberEquiv q (d+1) hcard
  rw [fiberDiff_zero_iff_constant]
  constructor
  · intro h a b hab
    have hh := h (q a) (r a).2 (r b).2
    have ha : r.symm (q a,(r a).2) = a := by
      apply r.injective
      rw [Equiv.apply_symm_apply]
      rfl
    have hb : r.symm (q a,(r b).2) = b := by
      apply r.injective
      rw [Equiv.apply_symm_apply]
      exact Prod.ext hab rfl
    simpa [r,ha,hb] using hh
  · intro h b i j
    exact h _ _ ((uniformFiberEquiv_symm_fst q (d+1) hcard (b,i)).trans
      (uniformFiberEquiv_symm_fst q (d+1) hcard (b,j)).symm)

theorem invariant_iff_constant_fiber [AddCommGroup A] [AddCommGroup B]
    (q : A →+ B) (f : A → ℤ) :
    InvariantUnder q.ker f ↔ ∀ a b, q a=q b → f a=f b := by
  constructor
  · intro h a b hab
    have ht : b-a ∈ q.ker := by
      change q (b-a)=0
      rw [map_sub,hab,sub_self]
    have hh := h a (b-a) ht
    have he : a+(b-a)=b := by abel
    rw [he] at hh
    exact hh.symm
  · intro h a t ht
    apply h
    rw [map_add,show q t=0 from ht,add_zero]

end BurnsideRankTwo
