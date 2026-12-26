module

public import BurnsideRankTwo.AnalyticPresentation
public import Mathlib

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088

def closedExponent (p k : ℕ) : ℕ :=
  let n := p ^ k
  ((p - 1) * (k * n ^ 2 + 6 * k) - (n - 1) * (n + 2 * p)) /
    (2 * (p - 1))

theorem closedExponent_unique (p k e : ℕ) (hp : p.Prime)
    (h : 2 * (p - 1) * e + (p ^ k - 1) * (p ^ k + 2 * p) =
      (p - 1) * (k * (p ^ k) ^ 2 + 6 * k)) :
    closedExponent p k = e := by
  unfold closedExponent
  dsimp
  have hnum : (p - 1) * (k * (p ^ k) ^ 2 + 6 * k) -
      (p ^ k - 1) * (p ^ k + 2 * p) = 2 * (p - 1) * e := by
    omega
  rw [hnum]
  exact Nat.mul_div_cancel_left e (by have := hp.two_le; omega)

theorem order_from_analytic_index (p k e : ℕ) (hp : p.Prime)
    [NeZero (p ^ k)]
    (hindex : (analyticRelationLattice (p ^ k)).relIndex
      (analyticCycleLattice (p ^ k)) = p ^ e)
    (hexponent : 2 * (p - 1) * (2 * k + e) + (p ^ k - 1) * (p ^ k + 2 * p) =
      (p - 1) * (k * (p ^ k) ^ 2 + 6 * k)) :
    Finite (H 2 (p ^ k) 2) ∧
    Nat.card (H 2 (p ^ k) 2) = p ^ closedExponent p k ∧
    2 * (p - 1) * closedExponent p k + (p ^ k - 1) * (p ^ k + 2 * p) =
      (p - 1) * (k * (p ^ k) ^ 2 + 6 * k) := by
  have he := closedExponent_unique p k (2 * k + e) hp hexponent
  have hcard : Nat.card (H 2 (p ^ k) 2) = p ^ closedExponent p k := by
    rw [order_eq_analytic_index, hindex, he, show 2 * k + e = k + k + e by omega]
    rw [pow_add, pow_add]
  have hf : Finite (H 2 (p ^ k) 2) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hp.ne_zero)
  exact ⟨hf, hcard, by rw [he]; exact hexponent⟩

end BurnsideRankTwo
