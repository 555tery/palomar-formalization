module

public import Mathlib

@[expose] public section

namespace BurnsideRankTwo

variable {R : Type*} [CommRing R]

def linearKernel (a b : R) : AddSubgroup (R × R) where
  carrier := {v | a * v.1 + b * v.2 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change a * x.1 + b * x.2 = 0 at hx
    change a * y.1 + b * y.2 = 0 at hy
    change a * (x.1 + y.1) + b * (x.2 + y.2) = 0
    linear_combination hx + hy
  neg_mem' := by
    intro x hx
    change a * x.1 + b * x.2 = 0 at hx
    change a * (-x.1) + b * (-x.2) = 0
    linear_combination -hx

theorem kernel_graph_right (a x y : R) (u : Rˣ) :
    a * x + (u : R) * y = 0 ↔ y = -(↑(u⁻¹) : R) * a * x := by
  constructor
  · intro h
    have h' : (u : R) * y = -(a * x) := by
      linear_combination h
    calc
      y = (↑(u⁻¹) : R) * ((u : R) * y) := by
        simp [← mul_assoc]
      _ = (↑(u⁻¹) : R) * (-(a * x)) := by rw [h']
      _ = -(↑(u⁻¹) : R) * a * x := by ring
  · intro h
    rw [h]
    calc
      a * x + (u : R) * (-(↑(u⁻¹) : R) * a * x) =
          a * x - ((u : R) * (↑(u⁻¹) : R)) * (a * x) := by ring
      _ = 0 := by simp

def kernelEquivRight (a : R) (u : Rˣ) : R ≃+ linearKernel a (u : R) where
  toFun x := ⟨(x, -(↑(u⁻¹) : R) * a * x), (kernel_graph_right a x _ u).2 rfl⟩
  invFun v := v.1.1
  left_inv _ := rfl
  right_inv v := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact ((kernel_graph_right a v.1.1 v.1.2 u).1 v.property).symm
  map_add' x y := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change -(↑(u⁻¹) : R) * a * (x + y) =
        -(↑(u⁻¹) : R) * a * x + -(↑(u⁻¹) : R) * a * y
      ring

theorem kernel_card_right (n : ℕ) [NeZero n]
    (a : ZMod n) (u : (ZMod n)ˣ) :
    Nat.card (linearKernel a (u : ZMod n)) = n := by
  rw [← Nat.card_congr (kernelEquivRight a u).toEquiv]
  rw [Nat.card_eq_fintype_card, ZMod.card]

def kernelSwap (a b : R) : linearKernel a b ≃+ linearKernel b a where
  toFun v := ⟨(v.1.2, v.1.1), by
    change b * v.1.2 + a * v.1.1 = 0
    rw [add_comm]
    exact v.property⟩
  invFun v := ⟨(v.1.2, v.1.1), by
    change a * v.1.2 + b * v.1.1 = 0
    rw [add_comm]
    exact v.property⟩
  left_inv _ := by apply Subtype.ext; rfl
  right_inv _ := by apply Subtype.ext; rfl
  map_add' _ _ := by apply Subtype.ext; rfl

theorem primitive_kernel_equiv (a b : R) (h : IsUnit a ∨ IsUnit b) :
    Nonempty (R ≃+ linearKernel a b) := by
  rcases h with ⟨u, hu⟩ | ⟨u, hu⟩
  · subst a
    exact ⟨(kernelEquivRight b u).trans (kernelSwap b (u : R))⟩
  · subst b
    exact ⟨kernelEquivRight a u⟩

theorem primitive_kernel_card (n : ℕ) [NeZero n] (a b : ZMod n)
    (h : IsUnit a ∨ IsUnit b) :
    Nat.card (linearKernel a b) = n := by
  obtain ⟨e⟩ := primitive_kernel_equiv a b h
  rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card]

theorem primitive_kernel_cyclic (n : ℕ) [NeZero n] (a b : ZMod n)
    (h : IsUnit a ∨ IsUnit b) :
    ∃ g : linearKernel a b, ∀ v : linearKernel a b, ∃ m : ℕ, v = m • g := by
  obtain ⟨e⟩ := primitive_kernel_equiv a b h
  refine ⟨e 1, fun v => ⟨(e.symm v).val, ?_⟩⟩
  rw [← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, AddEquiv.apply_symm_apply]

theorem root_eval_one_iff {K : Type*} [CommMonoid K] {n : ℕ} [NeZero n]
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) (r : ZMod n) :
    ζ ^ r.val = 1 ↔ r = 0 := by
  rw [hζ.pow_eq_one_iff_dvd]
  constructor
  · intro hd
    have hzero : r.val = 0 := by
      by_contra hne
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd
      exact (not_le_of_gt (ZMod.val_lt r)) hle
    rw [← ZMod.natCast_zmod_val r, hzero, Nat.cast_zero]
  · intro hr
    simp [hr]

theorem character_kernel_eq_linearKernel {K : Type*} [CommMonoid K]
    {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (a b : ZMod n) :
    {v : ZMod n × ZMod n | ζ ^ (a * v.1 + b * v.2).val = 1} =
      (linearKernel a b : Set (ZMod n × ZMod n)) := by
  ext v
  exact root_eval_one_iff hζ (a * v.1 + b * v.2)

theorem prime_power_primitive_kernel (p k a b : ℕ) (hp : p.Prime) (hk : 0 < k)
    (h : ¬ p ∣ a ∨ ¬ p ∣ b) :
    Nat.card (linearKernel (a : ZMod (p ^ k)) (b : ZMod (p ^ k))) = p ^ k := by
  letI : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  apply primitive_kernel_card
  exact h.imp (ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).2
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).2

end BurnsideRankTwo
