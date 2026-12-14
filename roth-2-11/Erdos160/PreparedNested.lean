module
public import Erdos160.InitialGeometry
public import Erdos160.NestedBohr

/-!
# Transporting the prepared data to the nested smoothing family

Here the integer scale is L. We retain all L² layers even if only
the first L are used by the phase policy. In particular, the first
shrink, doubling, inner thresholds and the two eventual applications
of the local Chang lemma use the same rank/radius bookkeeping.
-/

@[expose] public section

namespace E160.Audit

open Finset Real Erdos160

noncomputable section

variable {n : ℕ} [NeZero n] {x : Region n} {A : Finset (ZMod n)}

namespace InitialPrepared

variable (q : InitialPrepared x A)

def alpha := density q.A' q.B₁

theorem alpha_pos : 0 < q.alpha := by
  have hp : (0 : ℝ) < q.A'.card := by exact_mod_cast card_pos.mpr q.nonempty
  have hB : (0 : ℝ) < q.B₁.card := by exact_mod_cast card_pos.mpr (q.nonempty.mono q.subset)
  exact div_pos hp hB

theorem alpha_le : q.alpha ≤ 1 := by
  have hB : (0 : ℝ) < q.B₁.card := by exact_mod_cast card_pos.mpr (q.nonempty.mono q.subset)
  exact (div_le_one hB).mpr (by exact_mod_cast card_le_card q.subset)

theorem alpha_loss {L : ℝ} (ha : A.Nonempty) (hlog : log (2 / density A x.B) ≤ L) :
    -log q.alpha ≤ L := by
  have h := x.density_pos ha
  have he : 1 / q.alpha ≤ 2 / density A x.B := by
    rw [div_le_div_iff₀ q.alpha_pos h]
    have hh : 9999/10000*density A x.B ≤ q.alpha := q.mass₁
    linarith only [hh,h]
  rw [← log_inv,← one_div]
  exact (log_le_log (by have := q.alpha_pos; positivity) he).trans hlog

end InitialPrepared

structure PreparedNested (q : InitialPrepared x A) (L : ℕ) where
  Λ : Finset (Freq n)
  card : Λ.card = x.Λ.card
  rank : bohrRank Λ = x.d
  transport : ∀ t : ℝ, doubled (cyclicBohr x.Λ t) = cyclicBohr Λ t
  u : ℝ
  z : ℝ
  H : ℕ → Finset (ZMod n)
  nested : NestedBohr Λ q.s (L^2) u z H

theorem InitialPrepared.nested (q : InitialPrepared x A) (hodd : Odd n) {L : ℕ}
    (hL : 1 ≤ L) : Nonempty (PreparedNested q L) := by
  obtain ⟨Λ,hcard,hrank,heq,hreg⟩ := doubled_regular hodd x.Λ
  obtain ⟨u,z,H,h⟩ := nested_bohr (hreg q.s q.regular₂) (one_le_pow₀ (n := 2) hL)
  exact ⟨⟨Λ,hcard,hrank,heq,u,z,H,h⟩⟩

namespace PreparedNested

variable {q : InitialPrepared x A} {L : ℕ} (p : PreparedNested q L)

def D := cyclicBohr p.Λ p.u
def D₀ := cyclicBohr p.Λ p.z

theorem D_nonempty : p.D.Nonempty := cyclicBohr_nonempty _ p.nested.regular.1.le
theorem D₀_nonempty : p.D₀.Nonempty := cyclicBohr_nonempty _ p.nested.regular₀.1.le

theorem small : p.u ≤ initialScale x.d * q.s := by
  rw [initialScale, ← p.rank]
  exact p.nested.small

theorem u_le_one : p.u ≤ 1 :=
  p.nested.sub.trans (q.small₂.trans (q.small₁.trans x.small))

theorem z_le_one : p.z ≤ 1 := p.nested.sub₀.trans p.u_le_one

theorem hHS : p.H 0 ⊆ doubled (cyclicBohr x.Λ p.u) := by
  rw [p.transport]
  exact p.nested.hH₀

theorem radius : x.ρ ≤ p.z * (10^54 * x.d^4 * (L:ℝ)^2) ∧
    x.ρ ≤ p.u * (10^54 * x.d^4 * (L:ℝ)^2) :=
  p.nested.radius_cost p.rank (by simp) q.lower₁ q.lower₂

theorem index {i : ℕ} (hi : i < L) : i < L^2 := by
  exact hi.trans_le (by rw [sq]; exact Nat.le_mul_of_pos_left L (by omega))

theorem hbuf : ∀ i < L, p.H i ⊆ p.H (i+1) ∧ p.H (i+1) ⊆ p.D :=
  fun i hi => p.nested.hbuf i (index hi)

theorem stay {i : ℕ} (hi : i < L) {W : Finset (ZMod n)} (hW : W ⊆ p.H i) :
    ∀ x ∈ W, ∀ y ∈ p.D₀, x+y ∈ p.D :=
  fun a ha => p.nested.stay (index hi) a (hW ha)

theorem tuples {i : ℕ} (hi : i < L) {W : Finset (ZMod n)} (hW : W ⊆ p.H i) :
    ∀ j : ℕ, j ≤ 10 → ∀ u v : Fin j → ZMod n, (∀ k, u k ∈ p.D₀) →
      (∀ k, v k ∈ p.D₀) → ∀ a ∈ W, a + ∑ k, (u k-v k) ∈ p.H (i+1) :=
  fun j hj u v hu hv a ha => p.nested.tuple_buffer (index hi) j hj u v hu hv a (hW ha)

end PreparedNested

end
end E160.Audit

#print axioms E160.Audit.InitialPrepared.alpha_loss
#print axioms E160.Audit.InitialPrepared.nested
#print axioms E160.Audit.PreparedNested.radius
#print axioms E160.Audit.PreparedNested.tuples

