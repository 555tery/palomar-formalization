module

public import BurnsideRankTwo.PrimeBoundaryDegree
public import BurnsideRankTwo.PrimeGraphArithmetic
public import BurnsideRankTwo.PrimeIntBoundaryCore

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable (p : ℕ) [Fact p.Prime]

def primeTotal : ((ZMod p × ZMod p) → ZMod p) →ₗ[ZMod p] ZMod p where
  toFun f := ∑ v, f v
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' r f := by simp [Finset.mul_sum,smul_eq_mul,Pi.smul_apply]

theorem primeTotal_shiftDiff (a : ZMod p × ZMod p) (f : (ZMod p × ZMod p) → ZMod p) :
    primeTotal p (primeShiftDiff p a f) = 0 := by
  classical
  change (∑ v : ZMod p × ZMod p, (f (v+a) - f v)) = 0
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

#print axioms primeReduction_aug_map

end BurnsideRankTwo
