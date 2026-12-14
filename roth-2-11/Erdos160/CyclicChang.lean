module

public import Erdos160.LocalChangBounds
public import Erdos160.InitialDensity
/-!
# Local Chang in the normalized cyclic Fourier convention

The characters are the kernels of the discrete Fourier transform in
CyclicFourier. The new Bohr neighborhood stabilizes every large
frequency pointwise, and averaging these pointwise bounds gives the
multiplier guarantee used in the smoothing argument.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ZMod
open Finset

namespace Erdos160

variable {N : ℕ} [NeZero N]

def cyclicDFTChar (k : ZMod N) : Multiplicative (ZMod N) →* ℂ where
  toFun x := ZMod.stdAddChar (-(Multiplicative.toAdd x * k))
  map_one' := by simp
  map_mul' x y := by
    change ZMod.stdAddChar (-((Multiplicative.toAdd x + Multiplicative.toAdd y)*k)) = _
    rw [add_mul, neg_add, AddChar.map_add_eq_mul]

@[simp] theorem cyclicDFTChar_ofAdd (k x : ZMod N) :
    cyclicDFTChar k (Multiplicative.ofAdd x) = ZMod.stdAddChar (-(x*k)) := rfl

theorem cyclicHat_cyclicMu_as_sum (A : Finset (ZMod N)) (k : ZMod N) :
    cyclicHat (cyclicMu A) k = (∑ x ∈ A, ZMod.stdAddChar (-(x*k))) / (A.card : ℂ) := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [cyclicHat, ZMod.dft_apply, smul_eq_mul, cyclicMu_apply, mul_ite, mul_zero,
    Fintype.sum_ite_mem, ← sum_mul]
  rw [← mul_assoc, mul_comm (N : ℂ)⁻¹, mul_assoc, ← mul_div_assoc, inv_mul_cancel₀ hn,
    mul_one_div]

theorem cyclicMu_char_large {Y : Finset (ZMod N)} {k : ZMod N} {θ : ℝ} (hY : Y.Nonempty)
    (hk : θ ≤ ‖cyclicHat (cyclicMu Y) k‖) :
    ((Y.map Multiplicative.ofAdd.toEmbedding).card : ℝ) * θ ≤
      ‖∑ x ∈ Y.map Multiplicative.ofAdd.toEmbedding, cyclicDFTChar k x‖ := by
  rw [card_map, mul_comm, sum_map]
  rw [cyclicHat_cyclicMu_as_sum, norm_div, Complex.norm_natCast] at hk
  exact (le_div_iff₀ (by exact_mod_cast card_pos.mpr hY)).mp hk

theorem cyclicMu_multiplier_close {A : Finset (ZMod N)} {k : ZMod N} {τ : ℝ}
    (hA : A.Nonempty)
    (ha : ∀ x ∈ A, ‖1-ZMod.stdAddChar (-(x*k))‖ ≤ τ) :
    ‖cyclicHat (cyclicMu A) k - 1‖ ≤ τ := by
  have hc : (A.card : ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr hA).ne'
  rw [norm_sub_rev, cyclicHat_cyclicMu_as_sum, ← div_self hc, ← sub_div, norm_div,
    Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast card_pos.mpr hA)]
  have he : (A.card : ℂ) - ∑ x ∈ A, ZMod.stdAddChar (-(x*k)) =
      ∑ x ∈ A, (1-ZMod.stdAddChar (-(x*k))) := by simp [sum_sub_distrib]
  rw [he]
  refine (norm_sum_le _ _).trans ((sum_le_sum ha).trans ?_)
  rw [sum_const, nsmul_eq_mul, mul_comm]

theorem cyclic_local_chang {Λ : Finset (Multiplicative (ZMod N) →* ℂ)} {r θ τ ξ : ℝ}
    {Y : Finset (ZMod N)} {t : ℕ}
    (h : BohrRegular Λ r) (hr : r ≤ 1) (hY : Y ⊆ cyclicBohr Λ r)
    (hξ : 0 < ξ) (hden : ξ * (cyclicBohr Λ r).card ≤ Y.card)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (ht : 8/θ^2 * Real.log (4/ξ) ≤ (t:ℝ)) :
    ∃ (Λ' : Finset (Multiplicative (ZMod N) →* ℂ)) (r' : ℝ),
      Λ ⊆ Λ' ∧ Λ'.card ≤ Λ.card + t ∧ BohrRegular Λ' r' ∧ r' ≤ r ∧
      τ*r/(134217728*(bohrRank Λ)^2*t) ≤ r' ∧ cyclicBohr Λ' r' ⊆ cyclicBohr Λ r ∧
      ∀ k : ZMod N, θ ≤ ‖cyclicHat (cyclicMu Y) k‖ →
        (∀ x ∈ cyclicBohr Λ' r', ‖1-ZMod.stdAddChar (-(x*k))‖ ≤ τ) ∧
        ‖cyclicHat (cyclicMu (cyclicBohr Λ' r')) k - 1‖ ≤ τ := by
  classical
  let S := (univ.filter fun k : ZMod N => θ ≤ ‖cyclicHat (cyclicMu Y) k‖).image cyclicDFTChar
  let Y' := Y.map Multiplicative.ofAdd.toEmbedding
  have hsub : Y' ⊆ bohrFin Λ r := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact mem_bohrFin.mpr (mem_cyclicBohr.mp (hY hy))
  have hd : ξ * (bohrFin Λ r).card ≤ Y'.card := by
    rw [cyclicBohr_card] at hden
    rw [card_bohrFin, show Y'.card = Y.card from card_map _]
    exact hden
  have hc : (0:ℝ) < (cyclicBohr Λ r).card := by
    exact_mod_cast card_pos.mpr (cyclicBohr_nonempty Λ h.1.le)
  have hn : Y.Nonempty := card_pos.mp (by exact_mod_cast (mul_pos hξ hc).trans_le hden)
  have hspec : ∀ γ ∈ S, (Y'.card : ℝ) * θ ≤ ‖∑ x ∈ Y', γ x‖ := by
    intro γ hγ
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hγ
    exact cyclicMu_char_large hn (mem_filter.mp hk).2
  obtain ⟨Λ',r',hinc,hcard,hreg,hu,hl,hsub',he⟩ :=
    local_chang_bohr S h hr hsub hξ hd hθ hθ' hτ hτ' ht hspec
  refine ⟨Λ',r',hinc,hcard,hreg,hu,hl,?_,?_⟩
  · intro x hx
    exact mem_cyclicBohr.mpr (mem_bohrFin.mp (hsub' (mem_bohrFin.mpr (mem_cyclicBohr.mp hx))))
  · intro k hk
    have hk' : cyclicDFTChar k ∈ S := mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩,rfl⟩
    have hpt : ∀ x ∈ cyclicBohr Λ' r', ‖1-ZMod.stdAddChar (-(x*k))‖ ≤ τ :=
      fun x hx => he _ (mem_bohrFin.mpr (mem_cyclicBohr.mp hx)) _ hk'
    exact ⟨hpt,cyclicMu_multiplier_close (cyclicBohr_nonempty Λ' hreg.1.le) hpt⟩

end Erdos160

#print axioms Erdos160.cyclic_local_chang
