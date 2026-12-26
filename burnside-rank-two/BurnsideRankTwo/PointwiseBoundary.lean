module

public import BurnsideRankTwo.CyclicQuotientIndex
public import BurnsideRankTwo.CyclicQuotientKernel

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable {ι A B : Type*} [AddCommGroup A] [AddCommGroup B]

def pointwiseBoundary (D : ι → (B×B) →+ B) :
    ((ι → B) × (ι → B)) →+ (ι → B) where
  toFun x i := D i (x.1 i,x.2 i)
  map_zero' := by funext i; exact map_zero (D i)
  map_add' x y := by
    funext i
    exact map_add (D i) (x.1 i,x.2 i) (y.1 i,y.2 i)

theorem pointwiseBoundary_range (D : ι → (B×B) →+ B) :
    (pointwiseBoundary D).range=AddSubgroup.pi Set.univ (fun i => (D i).range) := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    intro i _
    exact ⟨(x.1 i,x.2 i),rfl⟩
  · intro hz
    classical
    have hh : ∀ i, ∃ x : B×B, D i x=z i := fun i => hz i (Set.mem_univ i)
    choose x hx using hh
    exact ⟨(fun i => (x i).1,fun i => (x i).2),funext hx⟩

theorem pointwiseBoundary_index [Fintype ι] (D : ι → (B×B) →+ B)
    (p : ℕ) (h : ∀ i, (D i).range.index=p) :
    (pointwiseBoundary D).range.index=p^(Fintype.card ι) := by
  rw [pointwiseBoundary_range,AddSubgroup.index_pi]
  simp [h]

noncomputable def pointwiseBoundaryKernelEquiv
    (D : ι → (B×B) →+ B) (e : ∀ i, (D i).ker ≃+ B) :
    (pointwiseBoundary D).ker ≃+ (ι → B) where
  toFun x i := e i ⟨(x.val.1 i,x.val.2 i),congrFun x.property i⟩
  invFun x := ⟨(fun i => ((e i).symm (x i)).val.1,
      fun i => ((e i).symm (x i)).val.2),by
    change pointwiseBoundary D _=0
    funext i
    exact ((e i).symm (x i)).property⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext <;> funext i
    · change ((e i).symm (e i ⟨(x.val.1 i,x.val.2 i),congrFun x.property i⟩)).val.1=x.val.1 i
      rw [AddEquiv.symm_apply_apply]
    · change ((e i).symm (e i ⟨(x.val.1 i,x.val.2 i),congrFun x.property i⟩)).val.2=x.val.2 i
      rw [AddEquiv.symm_apply_apply]
  right_inv x := by
    funext i
    change e i ⟨(((e i).symm (x i)).val.1,((e i).symm (x i)).val.2),_⟩=x i
    rw [show (⟨(((e i).symm (x i)).val.1,((e i).symm (x i)).val.2),_⟩ : (D i).ker) =
      (e i).symm (x i) from Subtype.ext rfl,AddEquiv.apply_symm_apply]
  map_add' x y := by
    funext i
    change e i _=e i _+e i _
    rw [← map_add]
    congr 1

def timesHom (n : ℕ) : A →+ A where
  toFun x := n • x
  map_zero' := by simp
  map_add' x y := nsmul_add x y n

def scaledSubgroup (n : ℕ) (H : AddSubgroup A) : AddSubgroup A :=
  H.map (timesHom n)

theorem scaledSubgroup_le (n : ℕ) (H : AddSubgroup A) : scaledSubgroup n H≤H := by
  rintro _ ⟨x,hx,rfl⟩
  exact H.nsmul_mem hx n

theorem scaledSubgroup_relIndex_equiv (n : ℕ) (H : AddSubgroup A) (e : H ≃+ B) :
    (scaledSubgroup n H).relIndex H=(timesHom (A:=B) n).range.index := by
  have hm : ((timesHom (A:=H) n).range).map H.subtype=scaledSubgroup n H := by
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨y.val,y.property,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨timesHom (A:=H) n ⟨y,hy⟩,⟨⟨y,hy⟩,rfl⟩,rfl⟩
  have ht : (⊤ : AddSubgroup H).map H.subtype=H := by rw [AddSubgroup.map_top,H.range_subtype]
  have hrel : (scaledSubgroup n H).relIndex H=(timesHom (A:=H) n).range.index := by
    calc
      _ = ((timesHom (A:=H) n).range.map H.subtype).relIndex
          ((⊤ : AddSubgroup H).map H.subtype) :=
        congrArg₂ AddSubgroup.relIndex hm.symm ht.symm
      _ = (timesHom (A:=H) n).range.relIndex ⊤ :=
        AddSubgroup.relIndex_map_map_of_injective _ _ H.subtype_injective
      _ = _ := AddSubgroup.relIndex_top_right _
  rw [hrel]
  have hmap : ((timesHom (A:=H) n).range).map e.toAddMonoidHom =
      (timesHom (A:=B) n).range := by
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      refine ⟨e y,?_⟩
      change n • e y=e (n • y)
      rw [map_nsmul]
    · rintro ⟨y,rfl⟩
      refine ⟨timesHom (A:=H) n (e.symm y),⟨e.symm y,rfl⟩,?_⟩
      change e (n • e.symm y)=n • y
      rw [map_nsmul,AddEquiv.apply_symm_apply]
  have hidx : ((timesHom (A:=H) n).range.map e.toAddMonoidHom).index =
      (timesHom (A:=H) n).range.index :=
    AddSubgroup.index_map_of_bijective (f:=e.toAddMonoidHom) e.bijective _
  rw [hmap] at hidx
  exact hidx.symm

abbrev CyclicTopComponent (n : ℕ) {m : ℕ} (q : ZMod n →+ ZMod m) :=
  ((ZMod n → ℤ) ⧸ periodicFunctions q)

def normalizedProductBoundary (n : ℕ) {m : ℕ} (q : ZMod n →+ ZMod m) (r : ι → ℕ) :
    ((ι → CyclicTopComponent n q) × (ι → CyclicTopComponent n q)) →+ (ι → CyclicTopComponent n q) :=
  pointwiseBoundary (fun i => cyclicQuotientBoundary n (r i) q)

theorem normalizedProductBoundary_index [Fintype ι] (n m p : ℕ) [NeZero n] [NeZero m]
    (q : ZMod n →+ ZMod m) (hq : Function.Surjective q)
    (hfiber : ∀ b : ZMod m, Nat.card {a : ZMod n // q a=b}=p) (r : ι → ℕ) :
    (normalizedProductBoundary n q r).range.index=p^(Fintype.card ι) := by
  apply pointwiseBoundary_index
  intro i
  rw [cyclicQuotientBoundary_range]
  exact cyclicQuotientDifference_index_uniform n m p q hq hfiber

noncomputable def normalizedProductBoundary_kernelEquiv (n : ℕ) [NeZero n] {m : ℕ}
    (q : ZMod n →+ ZMod m) (r : ι → ℕ) :
    (normalizedProductBoundary n q r).ker ≃+ (ι → CyclicTopComponent n q) :=
  pointwiseBoundaryKernelEquiv (fun i => cyclicQuotientBoundary n (r i) q)
    (fun i => cyclicQuotientBoundaryKernelEquiv n (r i) q)

theorem normalizedProductBoundary_scaled_index (n : ℕ) [NeZero n] {m : ℕ}
    (q : ZMod n →+ ZMod m) (r : ι → ℕ) (t : ℕ) :
    (scaledSubgroup t (normalizedProductBoundary n q r).ker).relIndex
      (normalizedProductBoundary n q r).ker=(timesHom (A:=ι → CyclicTopComponent n q) t).range.index :=
  scaledSubgroup_relIndex_equiv t (normalizedProductBoundary n q r).ker
    (normalizedProductBoundary_kernelEquiv n q r)

#print axioms pointwiseBoundary_index
#print axioms pointwiseBoundaryKernelEquiv
#print axioms scaledSubgroup_relIndex_equiv
#print axioms normalizedProductBoundary_index
#print axioms normalizedProductBoundary_scaled_index

end BurnsideRankTwo
