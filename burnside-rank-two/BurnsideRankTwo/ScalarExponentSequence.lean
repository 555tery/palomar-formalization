module

public import BurnsideRankTwo.ScalarIndexRecurrence
public import BurnsideRankTwo.IndexRecurrenceFactors

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088

noncomputable def scalarExponent (p k : ℕ) : ℕ :=
  Nat.log p (scalarIndex p k)

theorem scalarIndex_power_exists (p : ℕ) [Fact p.Prime] :
    ∀ k : ℕ, ∃ a : ℕ, scalarIndex p k = p^a := by
  apply Nat.twoStepInduction
  · exact ⟨0,by simpa using scalar_index_zero p⟩
  · exact ⟨p*(p-1)/2,scalar_index_one p⟩
  · intro k hk _
    obtain ⟨a,ha⟩ := hk
    obtain ⟨t,ht,_⟩ := scalar_index_factor p k
    refine ⟨t + a*p^2,?_⟩
    rw [ht,ha,← pow_mul,← pow_add]

theorem scalarIndex_eq_power (p k : ℕ) [Fact p.Prime] :
    scalarIndex p k = p^(scalarExponent p k) := by
  obtain ⟨a,ha⟩ := scalarIndex_power_exists p k
  unfold scalarExponent
  rw [ha,Nat.log_pow (Fact.out : p.Prime).one_lt]

theorem scalarExponent_zero (p : ℕ) : scalarExponent p 0 = 0 := by
  simp [scalarExponent,scalar_index_zero]

theorem scalarExponent_one_nat (p : ℕ) [Fact p.Prime] :
    scalarExponent p 1 = p*(p-1)/2 := by
  simp [scalarExponent,scalar_index_one,Nat.log_pow (Fact.out : p.Prime).one_lt]

theorem scalarExponent_one (p : ℕ) [Fact p.Prime] :
    (scalarExponent p 1 : ℚ) = (p : ℚ)*((p : ℚ)-1)/2 := by
  have hd := Nat.two_dvd_mul_sub_one p
  have he : 2*(p*(p-1)/2) = p*(p-1) := by omega
  have hcast := congrArg (fun x : ℕ => (x : ℚ)) he
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  push_cast [Nat.cast_sub hp] at hcast
  rw [scalarExponent_one_nat]
  nlinarith

theorem scalarExponent_step (p k : ℕ) [Fact p.Prime] :
    (scalarExponent p (k+2) : ℚ) = (p : ℚ)^2 * (scalarExponent p k : ℚ) +
      primitiveLength p ((k+2 : ℕ) : ℚ) ((p : ℚ)^(k+1)) := by
  obtain ⟨t,ht,hex⟩ := scalar_index_factor p k
  have hnat : scalarExponent p (k+2) = t + scalarExponent p k*p^2 := by
    change Nat.log p (scalarIndex p (k+2)) = _
    rw [ht]
    conv_lhs => rw [scalarIndex_eq_power p k]
    rw [← pow_mul,← pow_add,Nat.log_pow (Fact.out : p.Prime).one_lt]
  have htop := top_exponent_matches_primitiveLength p k t Fact.out hex
  have hnatq := congrArg (fun x : ℕ => (x : ℚ)) hnat
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow] at hnatq
  nlinarith [hnatq,htop]

theorem scalarIndex_exact_sequence (p : ℕ) [Fact p.Prime] :
    ∃ a : ℕ → ℕ,
      (∀ k, scalarIndex p k = p^(a k)) ∧ a 0 = 0 ∧
      (a 1 : ℚ) = (p : ℚ)*((p : ℚ)-1)/2 ∧
      (∀ k : ℕ, (a (k+2) : ℚ) = (p : ℚ)^2*(a k : ℚ) +
        primitiveLength p ((k+2 : ℕ) : ℚ) ((p : ℚ)^(k+1))) :=
  ⟨scalarExponent p,(fun k => scalarIndex_eq_power p k),scalarExponent_zero p,
    scalarExponent_one p,(fun k => scalarExponent_step p k)⟩

#print axioms scalarIndex_exact_sequence

end BurnsideRankTwo
