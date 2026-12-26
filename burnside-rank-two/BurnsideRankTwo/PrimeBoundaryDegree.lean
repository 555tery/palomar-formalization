module

public import BurnsideRankTwo.PrimeReduction

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable (p : ℕ) [Fact p.Prime]

def primeShiftDiff (a : ZMod p × ZMod p) :
    ((ZMod p × ZMod p) → ZMod p) →ₗ[ZMod p] ((ZMod p × ZMod p) → ZMod p) where
  toFun f v := f (v+a) - f v
  map_add' f g := by funext v; simp [Pi.add_apply]; ring
  map_smul' r f := by funext v; simp [Pi.smul_apply,smul_eq_mul]; ring

theorem shiftDiff_x_monomial (i j : ℕ) :
    primeShiftDiff p (1,0) (rawMonomial p i j) =
      ∑ r ∈ Finset.range i, (i.choose r : ZMod p) • rawMonomial p r j := by
  funext v
  change rawMonomial p i j (v+(1,0)) - rawMonomial p i j v = _
  simp only [rawMonomial,Prod.fst_add,Prod.snd_add,add_zero]
  have hex : (v.1+1)^i-v.1^i =
      ∑ r ∈ Finset.range i, v.1^r * (i.choose r : ZMod p) := by
    rw [add_pow,Finset.sum_range_succ]
    simp
  rw [← sub_mul,hex,Finset.sum_mul,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro r _
  simp [Pi.smul_apply,smul_eq_mul,rawMonomial]
  ring

theorem shiftDiff_y_monomial (i j : ℕ) :
    primeShiftDiff p (0,1) (rawMonomial p i j) =
      ∑ r ∈ Finset.range j, (j.choose r : ZMod p) • rawMonomial p i r := by
  funext v
  change rawMonomial p i j (v+(0,1)) - rawMonomial p i j v = _
  simp only [rawMonomial,Prod.fst_add,Prod.snd_add,add_zero]
  have hex : (v.2+1)^j-v.2^j =
      ∑ r ∈ Finset.range j, v.2^r * (j.choose r : ZMod p) := by
    rw [add_pow,Finset.sum_range_succ]
    simp
  rw [← mul_sub,hex,Finset.mul_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro r _
  simp [Pi.smul_apply,smul_eq_mul,rawMonomial]
  ring

theorem shiftDiff_x_degree_lower (d : ℕ) :
    (degreeSpan p (d+1)).map (primeShiftDiff p (1,0)) ≤ degreeSpan p d := by
  rw [Submodule.map_le_iff_le_comap,degreeSpan,Submodule.span_le]
  rintro _ ⟨i,j,hij,rfl⟩
  change primeShiftDiff p (1,0) (rawMonomial p i j) ∈ degreeSpan p d
  rw [shiftDiff_x_monomial]
  apply Submodule.sum_mem
  intro r hr
  simp only [Finset.mem_range] at hr
  exact (degreeSpan p d).smul_mem _ (rawMonomial_mem p (by omega))

theorem shiftDiff_y_degree_lower (d : ℕ) :
    (degreeSpan p (d+1)).map (primeShiftDiff p (0,1)) ≤ degreeSpan p d := by
  rw [Submodule.map_le_iff_le_comap,degreeSpan,Submodule.span_le]
  rintro _ ⟨i,j,hij,rfl⟩
  change primeShiftDiff p (0,1) (rawMonomial p i j) ∈ degreeSpan p d
  rw [shiftDiff_y_monomial]
  apply Submodule.sum_mem
  intro r hr
  simp only [Finset.mem_range] at hr
  exact (degreeSpan p d).smul_mem _ (rawMonomial_mem p (by omega))

theorem shiftDiff_x_degree_exact (d : ℕ) (hd : d+1 < p) :
    (degreeSpan p (d+1)).map (primeShiftDiff p (1,0)) = degreeSpan p d := by
  apply le_antisymm (shiftDiff_x_degree_lower p d)
  let S := (degreeSpan p (d+1)).map (primeShiftDiff p (1,0))
  have hmono (i : ℕ) : ∀ j, i+j ≤ d → rawMonomial p i j ∈ S := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro j hij
      have hbig : primeShiftDiff p (1,0) (rawMonomial p (i+1) j) ∈ S :=
        ⟨_,rawMonomial_mem p (by omega),rfl⟩
      rw [shiftDiff_x_monomial,Finset.sum_range_succ,Nat.choose_succ_self_right] at hbig
      have hsmall : (∑ r ∈ Finset.range i, ((i+1).choose r : ZMod p) • rawMonomial p r j) ∈ S := by
        apply Submodule.sum_mem
        intro r hr
        simp only [Finset.mem_range] at hr
        exact S.smul_mem _ (ih r hr j (by omega))
      have hfactor := S.sub_mem hbig hsmall
      rw [add_sub_cancel_left] at hfactor
      have hne : ((i+1 : ℕ) : ZMod p) ≠ 0 := by
        intro hz
        have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp hz
        exact (by omega : ¬ p ≤ i+1) (Nat.le_of_dvd (by omega) hdiv)
      have hr := S.smul_mem (((i+1 : ℕ) : ZMod p)⁻¹) hfactor
      rw [smul_smul,inv_mul_cancel₀ hne,one_smul] at hr
      exact hr
  rw [degreeSpan,Submodule.span_le]
  rintro _ ⟨i,j,hij,rfl⟩
  exact hmono i j hij

theorem prime_boundary_span_degree (hp : 2 ≤ p) :
    (degreeSpan p (p-1)).map (primeShiftDiff p (1,0)) ⊔
      (degreeSpan p (p-1)).map (primeShiftDiff p (0,1)) = degreeSpan p (p-2) := by
  have he : p-1 = p-2+1 := by omega
  rw [he,shiftDiff_x_degree_exact p (p-2) (by omega)]
  exact sup_eq_left.mpr (shiftDiff_y_degree_lower p (p-2))

#print axioms prime_boundary_span_degree

end BurnsideRankTwo
