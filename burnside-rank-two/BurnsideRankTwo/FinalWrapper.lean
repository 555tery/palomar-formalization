module

public import BurnsideRankTwo.Statement
public import BurnsideRankTwo.RecurrenceAssembly

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088

theorem metabelianBurnside_eq_H (n : ℕ) :
    MetabelianBurnside n = H 2 n 2 := rfl

theorem orderExponent_eq_closedExponent (p k : ℕ) :
    orderExponent p k = closedExponent p k := rfl

theorem challenge_from_index_recurrences (p : ℕ) (hp : p.Prime)
    (a c : ℕ → ℕ)
    (hindex : ∀ k : ℕ, ∀ [NeZero (p^k)],
      (analyticRelationLattice (p^k)).relIndex (analyticCycleLattice (p^k)) = p^(c k))
    (a0 : a 0 = 0) (c0 : c 0 = 0)
    (a1 : (a 1 : ℚ) = (p : ℚ) * ((p : ℚ)-1)/2)
    (c1 : (c 1 : ℚ) = ((p : ℚ)-1)*((p : ℚ)-2)/2)
    (astep : ∀ k : ℕ, (a (k+2) : ℚ) =
      (p : ℚ)^2 * (a k : ℚ) + primitiveLength p ((k+2 : ℕ) : ℚ) ((p : ℚ)^(k+1)))
    (cstep : ∀ k : ℕ, (c (k+2) : ℚ) =
      (c k : ℚ) + ((p : ℚ)^2-1)*(a k : ℚ) +
       primitiveLength p ((k+2 : ℕ) : ℚ) ((p : ℚ)^(k+1)) -
       ((p : ℚ)+1)*(p : ℚ)^(k+1) + 2)
    (k : ℕ) :
    Finite (MetabelianBurnside (p^k)) ∧
    Nat.card (MetabelianBurnside (p^k)) = p^orderExponent p k ∧
      2*(p-1)*orderExponent p k + (p^k-1)*(p^k+2*p) =
        (p-1)*(k*(p^k)^2+6*k) := by
  change Finite (H 2 (p^k) 2) ∧
    Nat.card (H 2 (p^k) 2) = p^closedExponent p k ∧
      2*(p-1)*closedExponent p k + (p^k-1)*(p^k+2*p) =
        (p-1)*(k*(p^k)^2+6*k)
  exact order_from_index_recurrences p hp a c hindex a0 c0 a1 c1 astep cstep k

#print axioms metabelianBurnside_eq_H
#print axioms orderExponent_eq_closedExponent
#print axioms challenge_from_index_recurrences

end BurnsideRankTwo
