module

-- DRAFT ONLY: these upstream modules must be supplied in a compatible,
-- authorized and module-system-ported dependency before compilation.
public import OrdemDaEsperaNosPrimos
public import LimiarDeMaranNoPlato

public section

namespace PrimePlateauCertificate

/-- The interval [1, p(p-1)+j] contains a p-term-AP-free subset
strictly larger than (p-1)^2. Only progressions with positive step count. -/
@[expose] def BreaksPlateau (p j : ℕ) : Prop :=
  ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (p * (p - 1) + j) ∧
    (∀ a d : ℕ, 0 < d → ¬ (∀ i : ℕ, i < p → a + i * d ∈ A)) ∧
    (p - 1)^2 < A.card

end PrimePlateauCertificate

open Erdos142Seven Erdos142PrimePlateau Erdos142FirstHorizon

private theorem breaks_iff (p j : ℕ) (prime : p.Prime) (hp : 3 ≤ p) :
    PrimePlateauCertificate.BreaksPlateau p j ↔
      firstFailure p ≤ p * (p - 1) + j := by
  have lo : start p ≤ p * (p - 1) + j := by
    simp [start, Nat.mul_comm]
  rw [Erdos142MixedPlateau.plateau_anywhere prime hp lo]
  constructor
  · rintro ⟨A, fit, free, large⟩
    have safe : (A : Set ℕ).IsAPOfLengthFree p :=
      (free_iff prime.one_lt _).mpr (by simpa using free)
    have cap := ProgressionProduct.card_le_maxCard fit safe
    change A.card ≤ r p (p * (p - 1) + j) at cap
    exact large.trans_le cap
  · intro h
    obtain ⟨A, fit, safe, size⟩ :=
      ProgressionProduct.extremizer prime.one_lt (p * (p - 1) + j)
    refine ⟨A, fit, ?_, ?_⟩
    · simpa using (free_iff prime.one_lt _).mp safe
    · change A.card = r p (p * (p - 1) + j) at size
      omega

theorem PrimePlateauCertificate.main_result :
    ∃ C P : ℕ, 1 ≤ C ∧ ∀ p ≥ P, p.Prime →
      ∃ j : ℕ, 1 ≤ j ∧
        PrimePlateauCertificate.BreaksPlateau p j ∧
        (∀ i : ℕ, i < j → ¬ PrimePlateauCertificate.BreaksPlateau p i) ∧
        (p : ℝ) < 800 * (j : ℝ) * Real.log p ∧
        (j : ℝ) * Real.log p ≤ (C : ℝ) * p := by
  obtain ⟨C, P, hC, bounds⟩ := Erdos142Adaptive.two_sided_wait
  refine ⟨C, max P 3, hC, ?_⟩
  intro p hp prime
  have p3 : 3 ≤ p := le_trans (le_max_right P 3) hp
  have pP : P ≤ p := le_trans (le_max_left P 3) hp
  have st : start p = p * (p - 1) := by simp [start, Nat.mul_comm]
  have val := Erdos142MixedPlateau.start_value prime
  have crit := Erdos142MixedPlateau.plateau_anywhere prime p3
    (show start p ≤ start p from le_rfl)
  have first_gt : p * (p - 1) < firstFailure p := by
    rw [← st]
    by_contra! h
    have bad := crit.mp h
    omega
  let j := firstFailure p - p * (p - 1)
  have jpos : 1 ≤ j := by dsimp [j]; omega
  have eq : p * (p - 1) + j = firstFailure p := by dsimp [j]; omega
  refine ⟨j, jpos, (breaks_iff p j prime p3).mpr (by omega), ?_, ?_⟩
  · intro i hi h
    have le := (breaks_iff p i prime p3).mp h
    omega
  · exact bounds p pP prime

#print axioms PrimePlateauCertificate.main_result
