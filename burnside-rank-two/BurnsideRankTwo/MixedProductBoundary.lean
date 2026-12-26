module

public import BurnsideRankTwo.PointwiseBoundary

@[expose] public section

namespace BurnsideRankTwo

variable {ι B : Type*} [AddCommGroup B]

def coordinateSwap (s : ι → Bool) : ((ι → B)×(ι → B)) ≃+ ((ι → B)×(ι → B)) where
  toFun z := (fun i => if s i then z.2 i else z.1 i,
    fun i => if s i then z.1 i else z.2 i)
  invFun z := (fun i => if s i then z.2 i else z.1 i,
    fun i => if s i then z.1 i else z.2 i)
  left_inv z := by
    apply Prod.ext <;> funext i <;> cases h : s i <;> simp [h]
  right_inv z := by
    apply Prod.ext <;> funext i <;> cases h : s i <;> simp [h]
  map_add' x y := by
    apply Prod.ext <;> funext i <;> cases h : s i <;> simp [h]

def mixedProductBoundary (n : ℕ) {m : ℕ} (q : ZMod n →+ ZMod m)
    (r : ι → ℕ) (s : ι → Bool) :
    ((ι → CyclicTopComponent n q)×(ι → CyclicTopComponent n q)) →+ (ι → CyclicTopComponent n q) :=
  (normalizedProductBoundary n q r).comp (coordinateSwap s).toAddMonoidHom

theorem mixedProductBoundary_range (n : ℕ) {m : ℕ} (q : ZMod n →+ ZMod m)
    (r : ι → ℕ) (s : ι → Bool) :
    (mixedProductBoundary n q r s).range=(normalizedProductBoundary n q r).range := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨coordinateSwap s x,rfl⟩
  · rintro ⟨x,rfl⟩
    refine ⟨(coordinateSwap s).symm x,?_⟩
    change normalizedProductBoundary n q r ((coordinateSwap s) ((coordinateSwap s).symm x))=_
    rw [AddEquiv.apply_symm_apply]

def mixedProductBoundary_kernelSwap (n : ℕ) {m : ℕ} (q : ZMod n →+ ZMod m)
    (r : ι → ℕ) (s : ι → Bool) :
    (mixedProductBoundary n q r s).ker ≃+ (normalizedProductBoundary n q r).ker where
  toFun x := ⟨coordinateSwap s x.val,x.property⟩
  invFun x := ⟨(coordinateSwap s).symm x.val,by
    change normalizedProductBoundary n q r ((coordinateSwap s) ((coordinateSwap s).symm x.val))=0
    rw [AddEquiv.apply_symm_apply]
    exact x.property⟩
  left_inv x := Subtype.ext (AddEquiv.symm_apply_apply _ _)
  right_inv x := Subtype.ext (AddEquiv.apply_symm_apply _ _)
  map_add' x y := Subtype.ext (map_add (coordinateSwap s) x.val y.val)

theorem mixedProductBoundary_index [Fintype ι] (n m p : ℕ) [NeZero n] [NeZero m]
    (q : ZMod n →+ ZMod m) (hq : Function.Surjective q)
    (hfiber : ∀ b : ZMod m, Nat.card {a : ZMod n // q a=b}=p)
    (r : ι → ℕ) (s : ι → Bool) :
    (mixedProductBoundary n q r s).range.index=p^(Fintype.card ι) := by
  rw [mixedProductBoundary_range]
  exact normalizedProductBoundary_index n m p q hq hfiber r

noncomputable def mixedProductBoundary_kernelEquiv (n : ℕ) [NeZero n] {m : ℕ}
    (q : ZMod n →+ ZMod m) (r : ι → ℕ) (s : ι → Bool) :
    (mixedProductBoundary n q r s).ker ≃+ (ι → CyclicTopComponent n q) :=
  (mixedProductBoundary_kernelSwap n q r s).trans (normalizedProductBoundary_kernelEquiv n q r)

theorem mixedProductBoundary_scaled_index (n : ℕ) [NeZero n] {m : ℕ}
    (q : ZMod n →+ ZMod m) (r : ι → ℕ) (s : ι → Bool) (t : ℕ) :
    (scaledSubgroup t (mixedProductBoundary n q r s).ker).relIndex
      (mixedProductBoundary n q r s).ker=(timesHom (A:=ι → CyclicTopComponent n q) t).range.index :=
  scaledSubgroup_relIndex_equiv t (mixedProductBoundary n q r s).ker
    (mixedProductBoundary_kernelEquiv n q r s)

#print axioms mixedProductBoundary_index
#print axioms mixedProductBoundary_scaled_index

end BurnsideRankTwo
