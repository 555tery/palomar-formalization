module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Tactic

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable (p : ℕ) [Fact p.Prime]

def primeFieldPoint (i : Fin p) : ZMod p := (i.val : ℕ)

theorem primeFieldPoint_injective : Function.Injective (primeFieldPoint p) := by
  intro i j h
  apply Fin.ext
  have he := congrArg ZMod.val h
  simpa [primeFieldPoint, ZMod.val_natCast_of_lt i.isLt,
    ZMod.val_natCast_of_lt j.isLt] using he

theorem univariate_powers_separate (a : Fin p → ZMod p)
    (h : ∀ x : ZMod p, ∑ i : Fin p, a i * x ^ (i : ℕ) = 0) : a = 0 :=
  Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero
    (primeFieldPoint_injective p) (fun j => h (primeFieldPoint p j))

def rectangleMonomial (ij : Fin p × Fin p) (xy : ZMod p × ZMod p) : ZMod p :=
  xy.1 ^ (ij.1 : ℕ) * xy.2 ^ (ij.2 : ℕ)

theorem rectangleMonomial_independent : LinearIndependent (ZMod p) (rectangleMonomial p) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha ij
  have hy (x : ZMod p) : (fun j : Fin p => ∑ i : Fin p, a (i,j) * x ^ (i : ℕ)) = 0 := by
    apply univariate_powers_separate p
    intro y
    have h := congrFun ha (x,y)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, rectangleMonomial,
      Fintype.sum_prod_type] at h
    calc
      _ = ∑ j : Fin p, ∑ i : Fin p, a (i,j) * (x ^ (i : ℕ) * y ^ (j : ℕ)) := by
        simp_rw [Finset.sum_mul, mul_assoc]
      _ = ∑ i : Fin p, ∑ j : Fin p, a (i,j) * (x ^ (i : ℕ) * y ^ (j : ℕ)) := Finset.sum_comm
      _ = 0 := h
  have hx : (fun i : Fin p => a (i,ij.2)) = 0 := by
    apply univariate_powers_separate p
    intro x
    exact congrFun (hy x) ij.2
  exact congrFun hx ij.1

abbrev TriangleIndex (p : ℕ) := {ij : Fin p × Fin p // (ij.1 : ℕ) + (ij.2 : ℕ) < p}

def triangularMonomial (ij : TriangleIndex p) : (ZMod p × ZMod p) → ZMod p :=
  rectangleMonomial p ij.val

theorem triangularMonomial_independent :
    LinearIndependent (ZMod p) (triangularMonomial p) :=
  (rectangleMonomial_independent p).comp _ Subtype.val_injective

theorem moments_surjective :
    Function.Surjective (fun a : Fin p → ZMod p => fun i : Fin p =>
      ∑ j : Fin p, a j * (primeFieldPoint p j) ^ (i : ℕ)) := by
  apply Finite.surjective_of_injective
  intro a b hab
  have hz : (fun j => a j - b j) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (primeFieldPoint_injective p)
    intro i
    have he := congrFun hab i
    simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    exact he
  funext j
  exact sub_eq_zero.mp (congrFun hz j)

#print axioms rectangleMonomial_independent
#print axioms moments_surjective

end BurnsideRankTwo
