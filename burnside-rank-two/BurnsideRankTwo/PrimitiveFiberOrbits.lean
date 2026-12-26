module

public import BurnsideRankTwo.ScalarSquareLift
public import BurnsideRankTwo.RankTwoNormGeometry
public import BurnsideRankTwo.ReductionFibers

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Finite A]

def fiberOrbitIndex (q : A →+ B) (h : A) (b : B) :=
  {c : A ⧸ AddSubgroup.zmultiples h //
    ∃ a : A, q a = b ∧ QuotientAddGroup.mk' (AddSubgroup.zmultiples h) a = c}

noncomputable def fiberOrbitRep (q : A →+ B) (h : A) (b : B)
    (i : fiberOrbitIndex q h b) : A := Classical.choose i.property

theorem fiberOrbitRep_q (q : A →+ B) (h : A) (b : B)
    (i : fiberOrbitIndex q h b) : q (fiberOrbitRep q h b i) = b :=
  (Classical.choose_spec i.property).1

theorem fiberOrbitRep_mk (q : A →+ B) (h : A) (b : B)
    (i : fiberOrbitIndex q h b) :
    QuotientAddGroup.mk' (AddSubgroup.zmultiples h) (fiberOrbitRep q h b i) = i.val :=
  (Classical.choose_spec i.property).2

noncomputable def fiberOrbitEquiv (q : A →+ B) (h : A) (b : B)
    (hh : q h = 0) :
    (fiberOrbitIndex q h b × Fin (addOrderOf h)) ≃ {a : A // q a=b} := by
  classical
  let H := AddSubgroup.zmultiples h
  let e := finEquivZMultiples (isOfFinAddOrder_of_finite h)
  have hle : H ≤ q.ker := by
    rw [AddSubgroup.zmultiples_le]
    exact hh
  let F : (fiberOrbitIndex q h b × Fin (addOrderOf h)) → {a : A // q a=b} :=
    fun x => ⟨fiberOrbitRep q h b x.1 + (e x.2).val,by
      rw [map_add,fiberOrbitRep_q,show q (e x.2).val=0 from hle (e x.2).property,add_zero]⟩
  apply Equiv.ofBijective F
  constructor
  · intro x y he
    have hv := congrArg Subtype.val he
    change fiberOrbitRep q h b x.1+(e x.2).val =
      fiberOrbitRep q h b y.1+(e y.2).val at hv
    let π := QuotientAddGroup.mk' H
    have hz (z : H) : π z.val = 0 := by
      change z.val ∈ π.ker
      rw [QuotientAddGroup.ker_mk']
      exact z.property
    have hπ := congrArg π hv
    rw [map_add,map_add,hz,hz,add_zero,add_zero] at hπ
    have hxy : x.1=y.1 := Subtype.ext ((fiberOrbitRep_mk q h b x.1).symm.trans
      (hπ.trans (fiberOrbitRep_mk q h b y.1)))
    rw [hxy] at hv
    have hj : x.2=y.2 := e.injective (Subtype.ext (add_left_cancel hv))
    exact Prod.ext hxy hj
  · intro x
    let π := QuotientAddGroup.mk' H
    let i : fiberOrbitIndex q h b := ⟨π x.val,⟨x.val,x.property,rfl⟩⟩
    have hz : x.val - fiberOrbitRep q h b i ∈ H := by
      rw [← QuotientAddGroup.ker_mk' H]
      change π (x.val-fiberOrbitRep q h b i)=0
      rw [map_sub,fiberOrbitRep_mk]
      change π x.val - π x.val = 0
      exact sub_self _
    let z : H := ⟨x.val-fiberOrbitRep q h b i,hz⟩
    refine ⟨(i,e.symm z),Subtype.ext ?_⟩
    change fiberOrbitRep q h b i + (e (e.symm z)).val=x.val
    rw [Equiv.apply_symm_apply]
    dsimp [z]
    abel

theorem fiberOrbitEquiv_apply (q : A →+ B) (h : A) (b : B)
    (hh : q h=0) (i : fiberOrbitIndex q h b) (j : Fin (addOrderOf h)) :
    (fiberOrbitEquiv q h b hh (i,j)).val =
      fiberOrbitRep q h b i + j.val • h := rfl

theorem orbit_step_order (p m : ℕ) (hp : p.Prime) (hm : 0 < m)
    (g : A) (hg : addOrderOf g=p*m) :
    addOrderOf (m • g)=p := by
  have hkill : p • (m • g)=0 := by
    rw [smul_smul,← hg,addOrderOf_nsmul_eq_zero]
  have hd : addOrderOf (m • g) ∣ p :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr hkill
  rcases (Nat.dvd_prime hp).mp hd with he | he
  · have hzero : m • g=0 := by
      simpa only [he,one_nsmul] using addOrderOf_nsmul_eq_zero (m • g)
    have hd' : p*m ∣ m := hg ▸ (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hzero)
    have hle := Nat.le_of_dvd hm hd'
    nlinarith [hp.two_le]
  · exact he

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem primitive_lift_order (p k : ℕ) [Fact p.Prime]
    (g : NormPlane p (k+2))
    (hg : IsUnit (reducePlane p (k+1) g).1 ∨ IsUnit (reducePlane p (k+1) g).2) :
    addOrderOf g = p^(k+2) := by
  have hp : p.Prime := Fact.out
  have hu : IsUnit g.1 ∨ IsUnit g.2 := by
    rcases hg with h|h
    · exact Or.inl ((reduction_unit_iff p k hp g.1).mp h)
    · exact Or.inr ((reduction_unit_iff p k hp g.2).mp h)
  obtain ⟨i,hi⟩ := cyclic_pair_of_unit_direction g hu
  rw [← zmultiples_card_order,hi]
  exact normDirection_card p (k+1) hp i

theorem primitive_lift_step_order (p k : ℕ) [Fact p.Prime]
    (g : NormPlane p (k+2))
    (hg : IsUnit (reducePlane p (k+1) g).1 ∨ IsUnit (reducePlane p (k+1) g).2) :
    addOrderOf (p^(k+1) • g) = p := by
  have hp : p.Prime := Fact.out
  apply orbit_step_order p (p^(k+1)) hp (pow_pos hp.pos _) g
  rw [primitive_lift_order p k g hg,pow_succ,mul_comm]

theorem primitive_lift_step_kernel (p k : ℕ) [Fact p.Prime]
    (g : NormPlane p (k+2)) :
    reducePlane p (k+1) (p^(k+1) • g) = 0 := by
  rw [map_nsmul]
  have hd := cyclic_pair_divides_exponent (p^(k+1)) (reducePlane p (k+1) g)
  rw [Nat.card_zmultiples,addOrderOf_dvd_iff_nsmul_eq_zero] at hd
  exact hd

theorem primitive_fiber_orbit_partition (p k : ℕ) [Fact p.Prime]
    (g : NormPlane p (k+2))
    (hg : IsUnit (reducePlane p (k+1) g).1 ∨ IsUnit (reducePlane p (k+1) g).2)
    (b : NormPlane p (k+1)) :
    ∃ e : (fiberOrbitIndex (reducePlane p (k+1)) (p^(k+1) • g) b × Fin p) ≃
      {a : NormPlane p (k+2) // reducePlane p (k+1) a=b},
    ∀ i j, (e (i,j)).val =
      fiberOrbitRep (reducePlane p (k+1)) (p^(k+1) • g) b i + j.val • (p^(k+1) • g) := by
  let q := reducePlane p (k+1)
  let h := p^(k+1) • g
  have ho : addOrderOf h=p := primitive_lift_step_order p k g hg
  have hh : q h=0 := primitive_lift_step_kernel p k g
  refine ⟨(Equiv.prodCongr (Equiv.refl _) (finCongr ho.symm)).trans
    (fiberOrbitEquiv q h b hh),?_⟩
  intro i j
  rw [show (((Equiv.prodCongr (Equiv.refl _) (finCongr ho.symm)).trans
      (fiberOrbitEquiv q h b hh)) (i,j)).val =
      (fiberOrbitEquiv q h b hh (i,finCongr ho.symm j)).val from rfl,
    fiberOrbitEquiv_apply]
  rfl

theorem fiber_orbit_sum [Fintype A] [DecidableEq A] [DecidableEq B]
    (q : A →+ B) (h : A) (b : B) (hh : q h=0)
    {M : Type*} [AddCommMonoid M] :
    ∃ T : Finset A, ∀ F : A → M,
      (∑ a : A, if q a=b then F a else 0) =
        ∑ t ∈ T, ∑ j ∈ Finset.range (addOrderOf h), F (t + j • h) := by
  classical
  let I := fiberOrbitIndex q h b
  letI : Finite (A ⧸ AddSubgroup.zmultiples h) :=
    Finite.of_surjective _ (QuotientAddGroup.mk'_surjective _)
  letI : Finite I := Finite.of_injective (fun i : I => i.val) Subtype.val_injective
  letI : Fintype I := Fintype.ofFinite I
  let rep := fiberOrbitRep q h b
  have hinj : Function.Injective rep := by
    intro i j he
    change fiberOrbitRep q h b i = fiberOrbitRep q h b j at he
    apply Subtype.ext
    rw [← fiberOrbitRep_mk q h b i,← fiberOrbitRep_mk q h b j,he]
  refine ⟨Finset.univ.image rep,?_⟩
  intro F
  have hs : (∑ a : A, if q a=b then F a else 0) =
      ∑ a : {a : A // q a=b}, F a.val := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype (Finset.univ.filter fun a => q a=b) (by simp) F
  rw [hs, Finset.sum_image hinj.injOn]
  calc
    _ = ∑ x : I × Fin (addOrderOf h), F (rep x.1 + x.2.val • h) := by
      symm
      exact Fintype.sum_equiv (fiberOrbitEquiv q h b hh) _ _
        (fun x => by rcases x with ⟨i,j⟩; rw [fiberOrbitEquiv_apply])
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Fin.sum_univ_eq_sum_range]

theorem primitive_fiber_orbit_sum (p k : ℕ) [Fact p.Prime]
    (g : NormPlane p (k+2))
    (hg : IsUnit (reducePlane p (k+1) g).1 ∨ IsUnit (reducePlane p (k+1) g).2)
    (b : NormPlane p (k+1))
    {M : Type*} [AddCommMonoid M] :
    ∃ T : Finset (NormPlane p (k+2)), ∀ F : NormPlane p (k+2) → M,
      (∑ a : NormPlane p (k+2), if reducePlane p (k+1) a=b then F a else 0) =
        ∑ t ∈ T, ∑ j ∈ Finset.range p, F (t + j • (p^(k+1) • g)) := by
  obtain ⟨T,hT⟩ := fiber_orbit_sum (reducePlane p (k+1)) (p^(k+1) • g) b
    (primitive_lift_step_kernel p k g) (M:=M)
  rw [primitive_lift_step_order p k g hg] at hT
  exact ⟨T,hT⟩

#print axioms primitive_fiber_orbit_sum

#print axioms primitive_fiber_orbit_partition

end BurnsideRankTwo
