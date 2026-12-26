module

public import BurnsideRankTwo.SignedScalarSaturation
public import BurnsideRankTwo.MixedProductBoundary
public import BurnsideRankTwo.UniformFiber
public import BurnsideRankTwo.EdgeArrayEquiv

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

noncomputable def rootCyclicQ_arrayEquiv (p k : ℕ) [Fact p.Prime] :
    RootCyclicQ p k ≃+ ((ZMod (p^k) × Fin (p-1)) → ℤ) := by
  classical
  have hp : p.Prime := Fact.out
  have he : p-1+1=p := Nat.sub_add_cancel hp.pos
  have hc : ∀ b : ZMod (p^k), Nat.card {a // reduceRing p k a=b}=p-1+1 := by
    intro b
    rw [he]
    exact reduction_fiber_card p k hp b
  let R := arrayReindexEquiv (uniformFiberEquiv (reduceRing p k) (p-1+1) hc)
  let f := (fiberDiff (ZMod (p^k)) (p-1)).comp R.toAddMonoidHom
  have hs : Function.Surjective f :=
    (fiberDiff_surjective _ _).comp R.surjective
  have hker : f.ker = periodicFunctions (reduceRing p k).toAddMonoidHom := by
    ext x
    change fiberDiff (ZMod (p^k)) (p-1) (R x)=0 ↔
      InvariantUnder (reduceRing p k).toAddMonoidHom.ker x
    exact (uniformFiber_diff_iff (reduceRing p k) (p-1) hc x).trans
      (invariant_iff_constant_fiber (reduceRing p k).toAddMonoidHom x).symm
  unfold RootCyclicQ
  rw [← hker]
  exact QuotientAddGroup.quotientKerEquivOfSurjective f hs

noncomputable def signedOmegaArrayEquiv (p k : ℕ) [Fact p.Prime] :
    (Chart (p^(k+1)) → RootCyclicQ p k) ≃+
      ((Chart (p^(k+1)) × (ZMod (p^k) × Fin (p-1))) → ℤ) where
  toFun f x := rootCyclicQ_arrayEquiv p k (f x.1) x.2
  invFun g i := (rootCyclicQ_arrayEquiv p k).symm (fun x => g (i,x))
  left_inv f := by
    funext i
    exact (rootCyclicQ_arrayEquiv p k).symm_apply_apply (f i)
  right_inv g := by
    funext x
    change (rootCyclicQ_arrayEquiv p k ((rootCyclicQ_arrayEquiv p k).symm
      (fun z => g (x.1,z)))) x.2 = g x
    rw [AddEquiv.apply_symm_apply]
  map_add' f g := by funext x; simp

theorem timesHom_integerArray_index {ι : Type*} [Fintype ι] (n : ℕ) :
    (timesHom (A:=ι → ℤ) n).range.index=n^Fintype.card ι := by
  classical
  have he : (timesHom (A:=ι → ℤ) n).range =
      AddSubgroup.pi Set.univ (fun _ : ι => AddSubgroup.zmultiples (n : ℤ)) := by
    ext f
    constructor
    · rintro ⟨g,rfl⟩ i _
      change (timesHom n g) i ∈ AddSubgroup.zmultiples (n : ℤ)
      rw [Int.mem_zmultiples_iff]
      exact ⟨g i,by simp [timesHom,Pi.smul_apply,nsmul_eq_mul]⟩
    · intro hf
      have hh (i : ι) : (n : ℤ) ∣ f i := Int.mem_zmultiples_iff.mp (hf i (Set.mem_univ _))
      choose g hg using hh
      refine ⟨g,?_⟩
      funext i
      simpa [timesHom,Pi.smul_apply,nsmul_eq_mul] using (hg i).symm
  rw [he,AddSubgroup.index_pi]
  simp [Int.index_zmultiples]

theorem timesHom_index_equiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (n : ℕ) :
    (timesHom (A:=A) n).range.index=(timesHom (A:=B) n).range.index := by
  have hmap : ((timesHom (A:=A) n).range).map e.toAddMonoidHom =
      (timesHom (A:=B) n).range := by
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      refine ⟨e y,?_⟩
      change n • e y=e (n • y)
      rw [map_nsmul]
    · rintro ⟨y,rfl⟩
      refine ⟨timesHom (A:=A) n (e.symm y),⟨e.symm y,rfl⟩,?_⟩
      change e (n • e.symm y)=n • y
      rw [map_nsmul,AddEquiv.apply_symm_apply]
  have hi := AddSubgroup.index_map_of_bijective (f:=e.toAddMonoidHom) e.bijective
    (timesHom (A:=A) n).range
  rw [hmap] at hi
  exact hi.symm

theorem signedOmega_scaled_index (p k : ℕ) [Fact p.Prime] :
    (timesHom (A:=Chart (p^(k+1)) → RootCyclicQ p k) (p^(k+1))).range.index =
      (p^(k+1))^(((p+1)*p^k)*(p^(k+1)-p^k)) := by
  classical
  rw [timesHom_index_equiv (signedOmegaArrayEquiv p k),timesHom_integerArray_index]
  congr 1
  rw [Fintype.card_prod,Fintype.card_prod,ZMod.card,Fintype.card_fin,
    ← Nat.card_eq_fintype_card,normalized_direction_count p k (Fact.out : p.Prime)]
  congr 1
  rw [pow_succ,Nat.mul_sub_left_distrib,mul_one]

theorem signedScalarQProjection_range_index_ne_zero (p k : ℕ) [Fact p.Prime] :
    (signedScalarQProjection p k).range.index≠0 := by
  have hi : (timesHom (A:=Chart (p^(k+1)) → RootCyclicQ p k) (p^(k+1))).range ≤
      (signedScalarQProjection p k).range := by
    intro x hx
    have hh := (signedScalarQ_saturation p k x).2 hx
    obtain ⟨f,_,rfl⟩ := hh
    exact ⟨f,rfl⟩
  have hdiv := AddSubgroup.index_dvd_of_le hi
  rw [signedOmega_scaled_index] at hdiv
  exact ne_zero_of_dvd_ne_zero (pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)) hdiv

#print axioms signedOmega_scaled_index
#print axioms signedScalarQProjection_range_index_ne_zero

end BurnsideRankTwo
