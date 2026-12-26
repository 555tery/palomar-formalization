module

public import BurnsideRankTwo.FinalArithmetic
public import BurnsideRankTwo.Recurrence

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088

theorem order_from_index_recurrences (p : ℕ) (hp : p.Prime)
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
    Finite (H 2 (p^k) 2) ∧ Nat.card (H 2 (p^k) 2) = p^closedExponent p k ∧
      2*(p-1)*closedExponent p k + (p^k-1)*(p^k+2*p) =
        (p-1)*(k*(p^k)^2+6*k) := by
  letI : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let w : ℕ → ℚ := fun j => (a j : ℚ) - (c j : ℚ)
  have hp1 : (p : ℚ) ≠ 1 := by exact_mod_cast hp.ne_one
  have w0 : w 0 = 0 := by simp [w,a0,c0]
  have w1 : w 1 = (p : ℚ)-1 := by
    change (a 1 : ℚ)-(c 1 : ℚ) = _
    rw [a1,c1]
    ring
  have wstep (j : ℕ) : w (j+2) = w j + ((p : ℚ)+1)*(p : ℚ)^(j+1)-2 := by
    change (a (j+2) : ℚ)-(c (j+2) : ℚ) = _
    rw [astep,cstep]
    simp only [w]
    ring
  have hr := order_exponent_of_recurrences (p : ℚ) hp1 (fun j => (a j : ℚ)) w
    (by simpa [a0]) a1 astep w0 w1 wstep k
  have hr' : 2*(k : ℚ) + (c k : ℚ) =
      (k : ℚ)*((p : ℚ)^k)^2/2 -
      ((p : ℚ)^k-1)*((p : ℚ)^k+2*(p : ℚ))/(2*((p : ℚ)-1)) + 3*(k : ℚ) := by
    calc
      2*(k : ℚ) + (c k : ℚ) = 2*(k : ℚ)+(a k : ℚ)-w k := by
        dsimp [w]
        ring
      _ = _ := hr
  have he : 2*((p : ℚ)-1)*(2*(k : ℚ)+(c k : ℚ)) +
      ((p : ℚ)^k-1)*((p : ℚ)^k+2*(p : ℚ)) =
      ((p : ℚ)-1)*((k : ℚ)*((p : ℚ)^k)^2+6*(k : ℚ)) := by
    rw [hr']
    field_simp [sub_ne_zero.mpr hp1]
    <;> ring
  have hp_le : 1 ≤ p := hp.one_lt.le
  have hn_le : 1 ≤ p^k := Nat.one_le_pow _ _ hp_le
  have hn : 2*(p-1)*(2*k+c k)+(p^k-1)*(p^k+2*p) =
      (p-1)*(k*(p^k)^2+6*k) := by
    have hh : ((2*(p-1)*(2*k+c k)+(p^k-1)*(p^k+2*p) : ℕ) : ℚ) =
        (( (p-1)*(k*(p^k)^2+6*k) : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub hp_le, Nat.cast_sub hn_le]
      exact he
    exact_mod_cast hh
  exact order_from_analytic_index p k (c k) hp (hindex k) hn

#print axioms order_from_index_recurrences

end BurnsideRankTwo
