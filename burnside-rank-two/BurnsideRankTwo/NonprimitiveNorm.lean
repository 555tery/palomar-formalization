module

public import BurnsideRankTwo.NonprimitivePower

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088
open scoped BigOperators

/-- Reindex a finite interval by residues and quotients. -/
theorem sum_range_stride {M : Type*} [AddCommMonoid M]
    (p l : ℕ) (f : ℕ → M) :
    (∑ i ∈ Finset.range (p*l), f i) =
      ∑ j ∈ Finset.range p, ∑ t ∈ Finset.range l, f (j+p*t) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [add_comm]

/-- A full lower norm splits into shifted norms along the p-th power.
This is integral, with no division or primitivity assumption. -/
theorem translatedNorm_stride {D : Type} [Group D] {d : ℕ}
    (b g : D) (p l : ℕ) (e : Edges D d) :
    translatedNorm b g (p*l) e =
      ∑ j ∈ Finset.range p, translatedNorm (b*g^j) (g^p) l e := by
  rw [translatedNorm_sum_apply, sum_range_stride]
  simp_rw [translatedNorm_sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro t _
  rw [pow_add, pow_mul, mul_assoc]

#print axioms sum_range_stride
#print axioms translatedNorm_stride

end BurnsideRankTwo
