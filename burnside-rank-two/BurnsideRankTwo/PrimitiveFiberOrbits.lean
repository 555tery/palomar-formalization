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
      rfl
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

theorem orbit_step_order (p m : ℕ) (hp : p.Prime) (hm : 0<m)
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
  apply Prod.ext <;> simp [nsmul_eq_mul]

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

#print axioms primitive_fiber_orbit_partition

end BurnsideRankTwo
