module

public import BurnsideRankTwo.QuotientNormDescent

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Finite A] [Finite B]

theorem uniform_fiber_sum_int {ι κ : Type*} [Fintype ι] [Fintype κ]
    (π : ι → κ) (p : ℕ) (hcard : ∀ j : κ, Nat.card {i // π i = j} = p)
    (f : κ → ℤ) :
    (∑ i : ι, f (π i)) = (p : ℤ) * ∑ j : κ, f j := by
  classical
  rw [← Fintype.sum_fiberwise' π f, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard, nsmul_eq_mul]

theorem primitive_direction_kernel_card (q : A →+ B) (H : AddSubgroup A) (p m : ℕ)
    (hm : 0 < m) (hH : Nat.card H = p*m) (hH' : Nat.card (H.map q) = m) :
    Nat.card (H ⊓ q.ker : AddSubgroup A) = p := by
  apply Nat.eq_of_mul_eq_mul_right hm
  rw [← hH', card_inter_ker_mul_card_map,hH,hH']

noncomputable def lowerSelected {κ : Type*} (H' : κ → AddSubgroup B)
    (S : κ → Prop) (j : κ) : B → ℤ := by
  classical
  exact if S j then subgroupIndicator (H' j) else 0

theorem selected_primitive_average_descends {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : A →+ B) (H : ι → AddSubgroup A) (H' : κ → AddSubgroup B)
    (π : ι → κ) (K : AddSubgroup A) (S : κ → Prop) (p : ℕ)
    (hmap : ∀ i, (H i).map q = H' (π i))
    (hker : ∀ i, Nat.card (H i ⊓ q.ker : AddSubgroup A) = p)
    (hsel : ∀ i, K ≤ H i ↔ S (π i)) (a : A) (i : ι) :
    subgroupAverage q.ker (selectedPrimitive H K i) a =
      (p : ℤ) * lowerSelected H' S (π i) (q a) := by
  classical
  by_cases hh : K ≤ H i
  · rw [selectedPrimitive,if_pos hh,quotient_average_indicator,hker,hmap,
      lowerSelected,if_pos ((hsel i).mp hh)]
  · rw [selectedPrimitive,if_neg hh,lowerSelected,if_neg (fun hs => hh ((hsel i).mpr hs))]
    simp [subgroupAverage]

theorem selected_primitive_sum_descends {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : A →+ B) (H : ι → AddSubgroup A) (H' : κ → AddSubgroup B)
    (π : ι → κ) (K : AddSubgroup A) (S : κ → Prop) (p : ℕ)
    (hmap : ∀ i, (H i).map q = H' (π i))
    (hker : ∀ i, Nat.card (H i ⊓ q.ker : AddSubgroup A) = p)
    (hsel : ∀ i, K ≤ H i ↔ S (π i))
    (hfiber : ∀ j : κ, Nat.card {i // π i = j} = p) (a : A) :
    subgroupAverage q.ker (∑ i : ι, selectedPrimitive H K i) a =
      (p : ℤ) * (p : ℤ) * ∑ j : κ, lowerSelected H' S j (q a) := by
  classical
  rw [average_sum]
  simp_rw [selected_primitive_average_descends q H H' π K S p hmap hker hsel]
  rw [← Finset.mul_sum, uniform_fiber_sum_int π p hfiber (fun j => lowerSelected H' S j (q a))]
  ring

theorem periodic_weighted_correction_descends {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : A →+ B) (H : ι → AddSubgroup A) (H' : κ → AddSubgroup B)
    (π : ι → κ) (K : AddSubgroup A) (S : κ → Prop) (p l : ℕ)
    (hp : p ≠ 0) (hL : Nat.card q.ker = (p*p))
    (hdiv : Nat.card K ∣ p*p*l) (hdiv' : Nat.card (K.map q) ∣ l)
    (hmap : ∀ i, (H i).map q = H' (π i))
    (hker : ∀ i, Nat.card (H i ⊓ q.ker : AddSubgroup A) = p)
    (hsel : ∀ i, K ≤ H i ↔ S (π i))
    (hfiber : ∀ j : κ, Nat.card {i // π i = j} = p)
    (hperiodic : InvariantUnder q.ker (normCorrection (p*p*l) H K))
    (a : A) :
    (normCorrection (p*p*l) H K) a =
      weightedNorm l (K.map q) (q a) - ∑ j : κ, lowerSelected H' S j (q a) := by
  classical
  have he := average_fixed q.ker _ hperiodic a
  rw [hL] at he
  unfold normCorrection at he
  rw [average_sub,quotient_average_weighted_norm q K (p*p) l hdiv hdiv',
    selected_primitive_sum_descends q H H' π K S p hmap hker hsel hfiber] at he
  simp only [Nat.cast_mul] at he
  have hpz : (p : ℤ) * (p : ℤ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hp) (by exact_mod_cast hp)
  apply mul_left_cancel₀ hpz
  rw [mul_sub]
  exact he.symm

#print axioms periodic_weighted_correction_descends

end BurnsideRankTwo
