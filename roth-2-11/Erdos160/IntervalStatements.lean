module

public import Erdos160.Transfer

/-!
# Unwrapping the bounds into ordinary interval statements

These two implications isolate the statement a reader can check without
depending on a local definition of an extremal number. The first converts
Mathlib's zero-based interval to the positive interval [1,N]. The second
quantifies over arbitrary maps into finite palettes: only the values in
[1,N] are inspected. Neither implication supplies its own premise.
-/

@[expose] public section

namespace E160

open Finset Filter Real

/-- Translating a positive interval by minus one neither creates
progressions nor identifies two elements. -/
theorem interval_card_le {N : ℕ} (A : Finset ℕ) (hs : A ⊆ Icc 1 N)
    (hf : ThreeAPFree (A : Set ℕ)) : A.card ≤ rothNumberNat N := by
  let B : Finset ℕ := A.image (fun a => a-1)
  have interval {a : ℕ} (ha : a ∈ A) := mem_Icc.mp (hs ha)
  have hc : B.card = A.card := by
    refine card_image_of_injOn ?_
    intro a ha b hb he
    change a - 1 = b - 1 at he
    have := interval ha
    have := interval hb
    omega
  have hr {a : ℕ} (ha : a ∈ B) : a+1 ∈ A ∧ a < N := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    have := interval hx
    refine ⟨?_,by omega⟩
    rwa [Nat.sub_add_cancel this.1]
  have hb : ThreeAPFree (B : Set ℕ) := by
    intro a ha b hbb c hcc he
    have hu := hf (hr ha).1 (hr hbb).1 (hr hcc).1 (by omega)
    omega
  rw [← hc]
  exact ThreeAPFree.le_rothNumberNat _ hb (fun _ hx => (hr hx).2) rfl

/-- The positive-interval version of the quantitative Roth estimate. -/
theorem roth_interval_of_exponent (hy : RothExponent (2 / 11)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N → ThreeAPFree (A : Set ℕ) →
      (A.card : ℝ) ≤ N * exp (-(c * log (N : ℝ) ^ ((2 : ℝ)/11))) := by
  obtain ⟨c,hc,h⟩ := hy
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with N hN
  intro A hs hf
  exact le_trans (by exact_mod_cast interval_card_le A hs hf) hN

/-- The minimum over natural-number labels is a lower bound for
the size of every finite palette that admits a valid colouring. -/
theorem colours_le_of_fin {N k : ℕ} (f : ℕ → Fin k)
    (hf : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 3*d ≤ N →
      3 ≤ ({f a, f (a+d), f (a+2*d), f (a+3*d)} : Finset (Fin k)).card) :
    h N ≤ k := by
  apply Nat.sInf_le (s := {k : ℕ | ∃ f, Good N k f})
  refine ⟨fun a => (f a).val, fun a _ _ => (f a).isLt, ?_⟩
  intro a d ha hd hend
  have hcard := card_image_of_injective
    ({f a, f (a+d), f (a+2*d), f (a+3*d)} : Finset (Fin k)) Fin.val_injective
  simp only [image_insert, image_singleton] at hcard
  exact (hf a d ha hd hend).trans hcard.ge

/-- The lower estimate for all admissible finite colourings, with the
four points and the number of colours visible in the statement. -/
theorem colours_interval_of_exponent (hy : ColourExponent (2 / 11)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, ∀ f : ℕ → Fin k,
      (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 3*d ≤ N →
        3 ≤ ({f a, f (a+d), f (a+2*d), f (a+3*d)} : Finset (Fin k)).card) →
      exp (c * log (N : ℝ) ^ ((2 : ℝ)/11)) ≤ (k : ℝ) := by
  obtain ⟨c,hc,h⟩ := hy
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with N hN
  intro k f hf
  exact hN.trans (by exact_mod_cast colours_le_of_fin f hf)

end E160
