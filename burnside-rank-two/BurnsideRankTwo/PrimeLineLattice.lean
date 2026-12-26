module

public import BurnsideRankTwo.DirectionCharts
public import BurnsideRankTwo.PrimitiveSpan
public import BurnsideRankTwo.CosetLattice
public import BurnsideRankTwo.Incidence

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable (p : ℕ) [Fact p.Prime]

def primeSlopeForm (c : ZMod p) : (ZMod p × ZMod p) →+ ZMod p where
  toFun v := v.2 - c*v.1
  map_zero' := by simp
  map_add' x y := by change x.2+y.2-c*(x.1+y.1) = _
                     change _ = (x.2-c*x.1)+(y.2-c*y.1)
                     ring

def primeVerticalForm : (ZMod p × ZMod p) →+ ZMod p where
  toFun v := v.1
  map_zero' := rfl
  map_add' _ _ := rfl

theorem primeSlopeForm_surjective (c : ZMod p) : Function.Surjective (primeSlopeForm p c) := by
  intro b
  exact ⟨(0,b),by simp [primeSlopeForm]⟩

theorem primeVerticalForm_surjective : Function.Surjective (primeVerticalForm p) := fun b => ⟨(b,0),rfl⟩

theorem primeSlopeForm_ker (c : ZMod p) : (primeSlopeForm p c).ker = slopeLine c := by
  ext v
  rw [mem_slope]
  change v.2-c*v.1 = 0 ↔ _
  exact sub_eq_zero

theorem primeVerticalForm_ker : (primeVerticalForm p).ker = verticalLine (0 : ZMod p) := by
  ext v
  rw [mem_vertical]
  change v.1 = 0 ↔ v.1 = 0*v.2
  simp

noncomputable def primeSlopeRow (cb : ZMod p × ZMod p) : (ZMod p × ZMod p) → ℤ :=
  fiberIndicator (primeSlopeForm p cb.1) cb.2

noncomputable def primeVerticalRow (b : ZMod p) : (ZMod p × ZMod p) → ℤ :=
  fiberIndicator (primeVerticalForm p) b

noncomputable def primeLineLattice : AddSubgroup ((ZMod p × ZMod p) → ℤ) :=
  AddSubgroup.closure (Set.range (primeSlopeRow p) ∪ Set.range (primeVerticalRow p))

theorem primeSlopeRow_mem (cb : ZMod p × ZMod p) : primeSlopeRow p cb ∈ primeLineLattice p :=
  AddSubgroup.subset_closure (Or.inl ⟨cb,rfl⟩)

theorem primeVerticalRow_mem (b : ZMod p) : primeVerticalRow p b ∈ primeLineLattice p :=
  AddSubgroup.subset_closure (Or.inr ⟨b,rfl⟩)

theorem primeLineLattice_eq_directionSum [Fintype (ZMod p ⊕ {c : ZMod p // ¬ IsUnit c})] :
    primeLineLattice p = directionSum (directionLine (R := ZMod p)) := by
  apply le_antisymm
  · rw [primeLineLattice, AddSubgroup.closure_le]
    rintro _ (⟨⟨c,b⟩,rfl⟩ | ⟨b,rfl⟩)
    · apply single_direction_mem _ (Sum.inl c)
      intro a t ht
      change t ∈ slopeLine c at ht
      rw [← primeSlopeForm_ker p c] at ht
      exact indicator_mem_periodic (primeSlopeForm p c) b a t ht
    · apply single_direction_mem _ (Sum.inr ⟨0,not_isUnit_zero⟩)
      intro a t ht
      change t ∈ verticalLine (0 : ZMod p) at ht
      rw [← primeVerticalForm_ker p] at ht
      exact indicator_mem_periodic (primeVerticalForm p) b a t ht
  · rw [directionSum_eq_span, AddSubgroup.closure_le]
    rintro f ⟨i,hf⟩
    rcases i with c | c
    · have hper : f ∈ periodicFunctions (primeSlopeForm p c) := by
        intro a t ht
        apply hf a t
        change t ∈ slopeLine c
        rw [← primeSlopeForm_ker p c]
        exact ht
      rw [← fiberIndicators_span (primeSlopeForm p c) (primeSlopeForm_surjective p c)] at hper
      have hsub : AddSubgroup.closure (Set.range (fiberIndicator (primeSlopeForm p c))) ≤
          primeLineLattice p := by
        rw [AddSubgroup.closure_le]
        rintro _ ⟨b,rfl⟩
        exact primeSlopeRow_mem p (c,b)
      exact hsub hper
    · have hc : c.val = 0 := by
        by_contra hn
        exact c.property (isUnit_iff_ne_zero.mpr hn)
      have hper : f ∈ periodicFunctions (primeVerticalForm p) := by
        intro a t ht
        apply hf a t
        change t ∈ verticalLine c.val
        rw [hc, ← primeVerticalForm_ker p]
        exact ht
      rw [← fiberIndicators_span (primeVerticalForm p) (primeVerticalForm_surjective p)] at hper
      have hsub : AddSubgroup.closure (Set.range (fiberIndicator (primeVerticalForm p))) ≤
          primeLineLattice p := by
        rw [AddSubgroup.closure_le]
        rintro _ ⟨b,rfl⟩
        exact primeVerticalRow_mem p b
      exact hsub hper

noncomputable def primePointDelta (a v : ZMod p × ZMod p) : ℤ := by
  classical
  exact if v = a then 1 else 0

theorem primeConstant_mem : (1 : (ZMod p × ZMod p) → ℤ) ∈ primeLineLattice p := by
  classical
  have he : (∑ b : ZMod p, primeVerticalRow p b) = 1 := by
    funext v
    simp only [Finset.sum_apply, Pi.one_apply, primeVerticalRow, fiberIndicator, primeVerticalForm,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single v.1]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  rw [← he]
  exact AddSubgroup.sum_mem _ (fun b _ => primeVerticalRow_mem p b)

theorem primePointMultiple_mem (a : ZMod p × ZMod p) :
    (p : ℤ) • primePointDelta p a ∈ primeLineLattice p := by
  classical
  have he : (p : ℤ) • primePointDelta p a =
      (∑ c : ZMod p, primeSlopeRow p (c, a.2-c*a.1)) + primeVerticalRow p a.1 - 1 := by
    funext v
    have hh (c : ZMod p) :
        v.2-c*v.1 = a.2-c*a.1 ↔ v.2-a.2 = (v.1-a.1)*c := by
      constructor <;> intro h <;> linear_combination h
    simp only [Pi.smul_apply, zsmul_eq_mul, primePointDelta, Pi.sub_apply, Pi.one_apply,
      Pi.add_apply, Finset.sum_apply, primeSlopeRow, primeVerticalRow, fiberIndicator,
      primeSlopeForm, primeVerticalForm, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    simp_rw [hh]
    rw [slope_norm_identity]
    by_cases h1 : v.1 = a.1 <;> by_cases h2 : v.2 = a.2 <;>
      simp [sub_eq_zero, h1, h2, Prod.ext_iff] <;> ring
  rw [he]
  apply (primeLineLattice p).sub_mem
  · apply (primeLineLattice p).add_mem
    · exact AddSubgroup.sum_mem _ (fun c _ => primeSlopeRow_mem p _)
    · exact primeVerticalRow_mem p _
  · exact primeConstant_mem p

theorem primeMultiple_mem (f : (ZMod p × ZMod p) → ℤ) :
    (p : ℤ) • f ∈ primeLineLattice p := by
  classical
  have he : (p : ℤ) • f = ∑ a : ZMod p × ZMod p, f a • ((p : ℤ) • primePointDelta p a) := by
    funext v
    rw [Finset.sum_apply, Finset.sum_eq_single v]
    · simp [primePointDelta, smul_eq_mul, mul_comm]
    · intro a _ ha
      simp [primePointDelta, Ne.symm ha]
    · simp
  rw [he]
  exact AddSubgroup.sum_mem _ (fun a _ => (primeLineLattice p).zsmul_mem (primePointMultiple_mem p a) (f a))

#print axioms primeLineLattice_eq_directionSum
#print axioms primeMultiple_mem

end BurnsideRankTwo
