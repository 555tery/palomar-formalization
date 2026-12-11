module

public import C96.Geometry

public section

theorem BehrendCertificate.main_result :
    ∀ C : ℝ, 2 * Real.sqrt (Real.log (250 / 73)) < C →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
          (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = y + y → x = z) ∧
          (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ))) ≤ (A.card : ℝ) := by
  exact QuandleResearch.Erdos142.erdos142_cairn_target

#print axioms BehrendCertificate.main_result
