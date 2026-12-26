module

public import BurnsideRankTwo.PrimeBoundaryDegree
public import BurnsideRankTwo.PrimeGraphArithmetic

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable (p : ℕ) [Fact p.Prime]

def primeTotal : ((ZMod p × ZMod p) → ZMod p) →ₗ[ZMod p] ZMod p where
  toFun f := ∑ v, f v
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' r f := by simp [Finset.mul_sum,smul_eq_mul,Pi.smul_apply]

def primeIntTotal : ((ZMod p × ZMod p) → ℤ) →+ ℤ where
  toFun f := ∑ v, f v
  map_zero' := by simp
  map_add' f g := by simp [Finset.sum_add_distrib]

theorem primeTotal_shiftDiff (a : ZMod p × ZMod p) (f : (ZMod p × ZMod p) → ZMod p) :
    primeTotal p (primeShiftDiff p a f) = 0 := by
  classical
  change (∑ v, f(v+a)-f v)=0
  rw [Finset.sum_sub_distrib,sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

theorem primeBoundaryDegree_le_aug :
    degreeSpan p (p-2) ≤ (primeTotal p).ker := by
  rw [← prime_boundary_span_degree p (Fact.out : p.Prime).two_le]
  apply sup_le
  · rintro _ ⟨f,_,rfl⟩
    exact primeTotal_shiftDiff p _ f
  · rintro _ ⟨f,_,rfl⟩
    exact primeTotal_shiftDiff p _ f

theorem primeIntTotal_pointDelta (a : ZMod p × ZMod p) :
    primeIntTotal p (primePointDelta p a) = 1 := by
  classical
  change (∑ v : ZMod p × ZMod p, if v=a then (1:ℤ) else 0)=1
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem primeReduction_total (f : (ZMod p × ZMod p) → ℤ) :
    primeTotal p (primeReduction p f) = (primeIntTotal p f : ZMod p) := by
  change ∑ v, (f v : ZMod p) = ((∑ v, f v : ℤ) : ZMod p)
  rw [Int.cast_sum]

theorem primeTotal_surjective : Function.Surjective (primeTotal p) := by
  intro b
  refine ⟨b • primeReduction p (primePointDelta p 0),?_⟩
  rw [map_smul,primeReduction_total,primeIntTotal_pointDelta]
  simp

theorem primeReduction_aug_map :
    ((primeIntTotal p).ker).map (primeReduction p) = (primeTotal p).ker.toAddSubgroup := by
  apply le_antisymm
  · rintro _ ⟨f,hf,rfl⟩
    change primeTotal p (primeReduction p f)=0
    rw [primeReduction_total,show primeIntTotal p f=0 from hf,Int.cast_zero]
  · intro f hf
    obtain ⟨g,hg⟩ := primeReduction_surjective p f
    have hz : (primeIntTotal p g : ZMod p)=0 := by
      rw [← primeReduction_total,hg]
      exact hf
    refine ⟨g-(primeIntTotal p g) • primePointDelta p 0,?_,?_⟩
    · change primeIntTotal p (g-(primeIntTotal p g) • primePointDelta p 0)=0
      rw [map_sub,map_zsmul,primeIntTotal_pointDelta,zsmul_eq_mul,mul_one,sub_self]
    · rw [map_sub,hg,map_zsmul]
      have hzero : (primeIntTotal p g) • primeReduction p (primePointDelta p 0) = 0 := by
        funext v
        simp only [Pi.smul_apply,zsmul_eq_mul,hz,zero_mul,Pi.zero_apply]
      rw [hzero,sub_zero]

def primeIntShiftDiff (a : ZMod p × ZMod p) :
    ((ZMod p × ZMod p) → ℤ) →+ ((ZMod p × ZMod p) → ℤ) where
  toFun f v := f(v+a)-f v
  map_zero' := by funext v; simp
  map_add' f g := by funext v; simp [Pi.add_apply]; ring

def primeIntBoundary :
    (((ZMod p × ZMod p) → ℤ) × ((ZMod p × ZMod p) → ℤ)) →+
      ((ZMod p × ZMod p) → ℤ) where
  toFun x := primeIntShiftDiff p (1,0) x.1 + primeIntShiftDiff p (0,1) x.2
  map_zero' := by simp
  map_add' x y := by change _ = _; simp only [Prod.fst_add,Prod.snd_add,map_add]; abel

theorem primeIntTotal_shiftDiff (a : ZMod p × ZMod p) (f : (ZMod p × ZMod p) → ℤ) :
    primeIntTotal p (primeIntShiftDiff p a f) = 0 := by
  change (∑ v, f(v+a)-f v)=0
  rw [Finset.sum_sub_distrib,sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

theorem primeIntBoundary_total (f : ((ZMod p × ZMod p) → ℤ) × ((ZMod p × ZMod p) → ℤ)) :
    primeIntTotal p (primeIntBoundary p f)=0 := by
  change primeIntTotal p (primeIntShiftDiff p (1,0) f.1 + primeIntShiftDiff p (0,1) f.2)=0
  rw [map_add,primeIntTotal_shiftDiff,primeIntTotal_shiftDiff,add_zero]

theorem pointDelta_shiftDiff (a t : ZMod p × ZMod p) :
    primeIntShiftDiff p t (primePointDelta p a) =
      primePointDelta p (a-t)-primePointDelta p a := by
  funext v
  have he : v+t=a ↔ v=a-t := add_eq_iff_eq_sub
  simp [primeIntShiftDiff,primePointDelta,he]

theorem primeDelta_x_mem_range (i : ℕ) (y : ZMod p) :
    primePointDelta p ((i : ZMod p),y)-primePointDelta p (0,y) ∈ (primeIntBoundary p).range := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hgen : -(primeIntShiftDiff p (1,0) (primePointDelta p (((i+1 : ℕ) : ZMod p),y))) ∈
        (primeIntBoundary p).range := by
      apply (primeIntBoundary p).range.neg_mem
      refine ⟨(primePointDelta p (((i+1 : ℕ) : ZMod p),y),0),?_⟩
      change primeIntShiftDiff p (1,0) _ + primeIntShiftDiff p (0,1) 0= _
      simp
    rw [pointDelta_shiftDiff] at hgen
    have he : ((((i+1 : ℕ) : ZMod p),y)-(1,0)) = ((i : ZMod p),y) := by
      ext <;> simp
    rw [he] at hgen
    have hh := (primeIntBoundary p).range.add_mem hgen ih
    convert hh using 1 <;> abel

theorem primeDelta_y_mem_range (i : ℕ) :
    primePointDelta p (0,(i : ZMod p))-primePointDelta p (0,0) ∈ (primeIntBoundary p).range := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hgen : -(primeIntShiftDiff p (0,1) (primePointDelta p (0,((i+1 : ℕ) : ZMod p))))) ∈
        (primeIntBoundary p).range := by
      apply (primeIntBoundary p).range.neg_mem
      refine ⟨(0,primePointDelta p (0,((i+1 : ℕ) : ZMod p))),?_⟩
      change primeIntShiftDiff p (1,0) 0 + primeIntShiftDiff p (0,1) _= _
      simp
    rw [pointDelta_shiftDiff] at hgen
    have he : ((0,((i+1 : ℕ) : ZMod p))-(0,1)) = (0,(i : ZMod p)) := by
      ext <;> simp
    rw [he] at hgen
    have hh := (primeIntBoundary p).range.add_mem hgen ih
    convert hh using 1 <;> abel

theorem primeDelta_mem_range (a : ZMod p × ZMod p) :
    primePointDelta p a-primePointDelta p 0 ∈ (primeIntBoundary p).range := by
  have h1 := primeDelta_x_mem_range p a.1.val a.2
  have h2 := primeDelta_y_mem_range p a.2.val
  rw [ZMod.natCast_zmod_val] at h1 h2
  have hh := (primeIntBoundary p).range.add_mem h1 h2
  convert hh using 1
  change _ = primePointDelta p (a.1,a.2)-primePointDelta p (0,a.2) +
    (primePointDelta p (0,a.2)-primePointDelta p 0)
  rw [Prod.mk.eta]
  abel

theorem primeIntBoundary_range : (primeIntBoundary p).range = (primeIntTotal p).ker := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact primeIntBoundary_total p x
  · intro f hf
    classical
    have he : f = ∑ a : ZMod p × ZMod p, f a • (primePointDelta p a-primePointDelta p 0) := by
      funext v
      simp only [Finset.sum_apply,Pi.smul_apply,zsmul_eq_mul,Pi.sub_apply,mul_sub]
      rw [Finset.sum_sub_distrib,← Finset.sum_mul]
      have hz : ∑ a : ZMod p × ZMod p, f a = 0 := hf
      rw [hz,zero_mul,sub_zero,Finset.sum_eq_single v]
      · simp [primePointDelta]
      · intro a _ ha; simp [primePointDelta,Ne.symm ha]
      · simp
    rw [he]
    exact AddSubgroup.sum_mem _ (fun a _ => (primeIntBoundary p).range.zsmul_mem (primeDelta_mem_range p a) (f a))

noncomputable def primeIntBoundaryLattice : AddSubgroup ((ZMod p × ZMod p) → ℤ) :=
  ((primeLineLattice p).prod (primeLineLattice p)).map (primeIntBoundary p)

theorem primeBoundaryMultiple_mem {f : (ZMod p × ZMod p) → ℤ} (hf : f ∈ (primeIntTotal p).ker) :
    (p : ℤ) • f ∈ primeIntBoundaryLattice p := by
  rw [← primeIntBoundary_range p] at hf
  obtain ⟨g,rfl⟩ := hf
  refine ⟨(p : ℤ) • g,⟨primeMultiple_mem p g.1,primeMultiple_mem p g.2⟩,?_⟩
  rw [map_zsmul]

#print axioms primeReduction_aug_map
#print axioms primeIntBoundary_range
#print axioms primeBoundaryMultiple_mem

end BurnsideRankTwo
