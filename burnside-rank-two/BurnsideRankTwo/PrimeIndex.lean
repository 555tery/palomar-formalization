module

public import BurnsideRankTwo.PrimeReduction
public import BurnsideRankTwo.LatticeIndex
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.LinearAlgebra.Dimension.RankNullity

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable (p : ℕ) [Fact p.Prime]

theorem primeAffinePower_mem (c : ZMod p) (d : ℕ) :
    (fun v : ZMod p × ZMod p => (c*v.1+v.2)^d) ∈ primeLineSpan p := by
  classical
  have he : (fun v : ZMod p × ZMod p => (c*v.1+v.2)^d) =
      ∑ b : ZMod p, b^d • primeReduction p (primeSlopeRow p (-c,b)) := by
    funext v
    rw [Finset.sum_apply, Finset.sum_eq_single (c*v.1+v.2)]
    · simp [primeReduction,primeSlopeRow,fiberIndicator,primeSlopeForm,add_comm]
    · intro b _ hb
      have hh : v.2+c*v.1 ≠ b := by
        simpa [add_comm] using Ne.symm hb
      simp [primeReduction,primeSlopeRow,fiberIndicator,primeSlopeForm,hh]
    · simp
  rw [he]
  apply Submodule.sum_mem
  intro b _
  exact (primeLineSpan p).smul_mem _ (Submodule.subset_span (Or.inl ⟨(-c,b),rfl⟩))

theorem choose_cast_ne_zero {d i : ℕ} (hi : i ≤ d) (hd : d < p) :
    (d.choose i : ZMod p) ≠ 0 := by
  intro h
  have hdiv : p ∣ d.choose i := (ZMod.natCast_eq_zero_iff _ _).mp h
  have hf : p ∣ d.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hi]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdiv _) _
  exact (not_le_of_gt hd) ((Fact.out : p.Prime).dvd_factorial.mp hf)

theorem lowMonomial_mem_lineSpan (i j : ℕ) (hij : i+j < p) :
    rawMonomial p i j ∈ primeLineSpan p := by
  classical
  let d := i+j
  let I : Fin p := ⟨i,by omega⟩
  let m : Fin p → ZMod p := fun r => if r = I then (d.choose i : ZMod p)⁻¹ else 0
  obtain ⟨a,ha⟩ := moments_surjective p m
  have hm (r : Fin p) : (∑ k : Fin p, a k * (primeFieldPoint p k)^(r : ℕ)) = m r :=
    congrFun ha r
  have hc : (d.choose i : ZMod p) ≠ 0 :=
    choose_cast_ne_zero p (by dsimp [d]; omega) (by exact hij)
  have he : (∑ k : Fin p, a k • (fun v : ZMod p × ZMod p =>
      (primeFieldPoint p k*v.1+v.2)^d)) = rawMonomial p i j := by
    funext v
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,rawMonomial]
    calc
      _ = ∑ k : Fin p, ∑ r ∈ Finset.range (d+1),
          (a k * (primeFieldPoint p k)^r) *
            (v.1^r * v.2^(d-r) * (d.choose r : ZMod p)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [add_pow,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        rw [mul_pow]
        ring
      _ = ∑ r ∈ Finset.range (d+1),
          (∑ k : Fin p, a k * (primeFieldPoint p k)^r) *
            (v.1^r * v.2^(d-r) * (d.choose r : ZMod p)) := by
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_eq_single i]
        · rw [show (∑ k : Fin p, a k * (primeFieldPoint p k)^i) = m I from hm I]
          simp only [m,if_pos rfl]
          rw [show d-i=j by dsimp [d]; omega]
          calc
            _ = ((d.choose i : ZMod p)⁻¹ * (d.choose i : ZMod p)) * (v.1^i*v.2^j) := by ring
            _ = _ := by rw [inv_mul_cancel₀ hc,one_mul]
        · intro r hr hrne
          have hrp : r < p := by
            simp only [Finset.mem_range] at hr
            omega
          let R : Fin p := ⟨r,hrp⟩
          have hRI : R ≠ I := fun h => hrne (congrArg Fin.val h)
          rw [show (∑ k : Fin p, a k * (primeFieldPoint p k)^r) = m R from hm R]
          simp [m,hRI]
        · intro hi
          exact (hi (Finset.mem_range.mpr (by dsimp [d]; omega))).elim
  rw [← he]
  exact Submodule.sum_mem _ (fun k _ => (primeLineSpan p).smul_mem _ (primeAffinePower_mem p _ _))

theorem degreeSpan_le_primeLineSpan : degreeSpan p (p-1) ≤ primeLineSpan p := by
  rw [degreeSpan,Submodule.span_le]
  rintro _ ⟨i,j,hij,rfl⟩
  apply lowMonomial_mem_lineSpan
  have := (Fact.out : p.Prime).two_le
  omega

theorem primeLineSpan_eq_degreeSpan : primeLineSpan p = degreeSpan p (p-1) :=
  le_antisymm (primeLineSpan_le_degreeSpan p) (degreeSpan_le_primeLineSpan p)

theorem degreeSpan_eq_triangularSpan :
    degreeSpan p (p-1) = Submodule.span (ZMod p) (Set.range (triangularMonomial p)) := by
  apply le_antisymm
  · rw [degreeSpan,Submodule.span_le]
    rintro _ ⟨i,j,hij,rfl⟩
    have hp := (Fact.out : p.Prime).two_le
    have hi : i < p := by omega
    have hj : j < p := by omega
    have hij' : i+j < p := by omega
    exact Submodule.subset_span ⟨⟨(⟨i,hi⟩,⟨j,hj⟩),hij'⟩,rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨ij,rfl⟩
    have h := ij.property
    exact rawMonomial_mem p (by omega)

theorem primeLineSpan_finrank :
    Module.finrank (ZMod p) (primeLineSpan p) = Fintype.card (TriangleIndex p) := by
  rw [primeLineSpan_eq_degreeSpan,degreeSpan_eq_triangularSpan]
  exact finrank_span_eq_card (triangularMonomial_independent p)

def triangleIndexEquiv (n : ℕ) : TriangleIndex n ≃ (Σ i : Fin n, Fin (n-i.val)) where
  toFun x := ⟨x.val.1,⟨x.val.2.val,by have := x.property; omega⟩⟩
  invFun x := by
    have hi : x.2.val < n := by have := x.2.isLt; omega
    have hj : x.1.val+x.2.val < n := by have := x.2.isLt; omega
    exact ⟨(x.1,⟨x.2.val,hi⟩),hj⟩
  left_inv x := rfl
  right_inv x := rfl

theorem triangle_sum_twice (n : ℕ) : 2 * (∑ i : Fin n, (n - i.val)) = n*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have he : (∑ i : Fin n, (n+1 - (i.succ : ℕ))) = ∑ i : Fin n, (n - i.val) := by
      apply Finset.sum_congr rfl
      intro i _
      simp
    rw [Fin.val_zero,Nat.sub_zero,he]
    nlinarith

theorem triangle_card_twice (n : ℕ) : 2 * Fintype.card (TriangleIndex n) = n*(n+1) := by
  rw [Fintype.card_congr (triangleIndexEquiv n),Fintype.card_sigma]
  simpa only [Fintype.card_fin] using triangle_sum_twice n

theorem primeLineQuotient_finrank :
    Module.finrank (ZMod p)
      (((ZMod p × ZMod p) → ZMod p) ⧸ primeReducedLattice p) =
      p*(p-1)/2 := by
  have h := Submodule.finrank_quotient_add_finrank (primeReducedLattice p)
  rw [← primeLineSpan_eq_reducedLattice,primeLineSpan_finrank,
    Module.finrank_fintype_fun_eq_card,Fintype.card_prod,ZMod.card] at h
  have ht := triangle_card_twice p
  have hp := (Fact.out : p.Prime).two_le
  rw [Nat.mul_add,Nat.mul_one] at ht
  rw [← primeLineSpan_eq_reducedLattice, Nat.mul_sub_left_distrib,Nat.mul_one]
  omega

theorem primeLineLattice_index :
    (primeLineLattice p).index = p^(p*(p-1)/2) := by
  rw [projection_index (primeReduction p) (primeReduction_surjective p),
    inf_eq_right.mpr (primeReduction_kernel_le p),AddSubgroup.relIndex_self,mul_one]
  change Nat.card (((ZMod p × ZMod p) → ZMod p) ⧸ primeReducedLattice p) = _
  classical
  let Q := (((ZMod p × ZMod p) → ZMod p) ⧸ primeReducedLattice p)
  letI : Fintype Q := Fintype.ofFinite Q
  change Nat.card Q = _
  calc
    Nat.card Q = Fintype.card Q := Nat.card_eq_fintype_card
    _ = Fintype.card (ZMod p) ^ Module.finrank (ZMod p) Q := Module.card_eq_pow_finrank
    _ = _ := by rw [ZMod.card,primeLineQuotient_finrank]

#print axioms primeLineLattice_index

end BurnsideRankTwo
