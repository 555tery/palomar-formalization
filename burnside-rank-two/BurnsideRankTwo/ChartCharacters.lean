module

public import BurnsideRankTwo.GraphCharacters
public import BurnsideRankTwo.Pessolano.Torus
public import BurnsideRankTwo.DirectionCharts

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088
open scoped BigOperators

variable {R : Type} [CommRing R] {n : ℕ} [NeZero n]

theorem modpow_monoid {M : Type*} [Monoid M] {z : M} (h : z^n = 1) (k : ℕ) :
    z^(k%n) = z^k := by
  calc
    _ = z^(k%n) * (z^n)^(k/n) := by rw [h, one_pow, mul_one]
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

noncomputable def torusChar {ζ : R} (hζ : ζ^n = 1) (a b : ZMod n) :
    Binary.A n →* R where
  toFun g := ζ^((a*(Binary.xy g).1 + b*(Binary.xy g).2).val)
  map_one' := by simp
  map_mul' x y := by
    change ζ^((a*(Binary.xy (x*y)).1 + b*(Binary.xy (x*y)).2).val) =
      ζ^((a*(Binary.xy x).1 + b*(Binary.xy x).2).val) *
      ζ^((a*(Binary.xy y).1 + b*(Binary.xy y).2).val)
    rw [Binary.xy_mul]
    have he : a*(Binary.xy x + Binary.xy y).1 + b*(Binary.xy x + Binary.xy y).2 =
        (a*(Binary.xy x).1 + b*(Binary.xy x).2) +
        (a*(Binary.xy y).1 + b*(Binary.xy y).2) := by simp only [Prod.fst_add, Prod.snd_add]; ring
    rw [he, ZMod.val_add, modpow_monoid hζ, pow_add]

theorem torusChar_X {ζ : R} (hζ : ζ^n=1) (a b : ZMod n) :
    torusChar hζ a b (Binary.X n) = ζ^a.val := by
  change ζ^((a*(Binary.xy (Binary.X n)).1+b*(Binary.xy (Binary.X n)).2).val) = _
  simp

theorem torusChar_Y {ζ : R} (hζ : ζ^n=1) (a b : ZMod n) :
    torusChar hζ a b (Binary.Y n) = ζ^b.val := by
  change ζ^((a*(Binary.xy (Binary.Y n)).1+b*(Binary.xy (Binary.Y n)).2).val) = _
  simp

theorem root_pow_val_one {ζ : R} (hζ : ζ^n = 1) : ζ^((1 : ZMod n).val) = ζ := by
  rw [← Nat.cast_one, ZMod.val_natCast, modpow_monoid hζ, pow_one]

abbrev Chart (n : ℕ) := ZMod n ⊕ {c : ZMod n // ¬ IsUnit c}

noncomputable def chartChar {ζ : R} (hζ : ζ^n=1) (i : Chart n) : Binary.A n →* R :=
  match i with
  | Sum.inl c => torusChar hζ (-c) 1
  | Sum.inr c => torusChar hζ 1 (-c.val)

def chartWord (i : Chart n) : Words 2 :=
  match i with
  | Sum.inl c => FreeGroup.of 0 * (FreeGroup.of 1)^c.val
  | Sum.inr c => FreeGroup.of 1 * (FreeGroup.of 0)^c.val.val

def chartVector (i : Chart n) : ZMod n × ZMod n :=
  match i with
  | Sum.inl c => (1,c)
  | Sum.inr c => (c.val,1)

theorem xy_pow (a : Binary.A n) (k : ℕ) : Binary.xy (a^k) = k • Binary.xy a := by
  simp [Binary.xy]

theorem chartWord_xy (i : Chart n) : Binary.xy (Binary.P n (chartWord i)) = chartVector i := by
  rcases i with c|c
  · simp [chartWord, chartVector, Binary.xy_mul, xy_pow, nsmul_eq_mul]
  · simp [chartWord, chartVector, Binary.xy_mul, xy_pow, nsmul_eq_mul]

theorem chartChar_one_iff_mem {ζ : R} (hζ : IsPrimitiveRoot ζ n) (i : Chart n)
    (g : Binary.A n) :
    chartChar hζ.pow_eq_one i g = 1 ↔ Binary.xy g ∈ directionLine i := by
  rcases i with c|c
  · change ζ^(((-c)*(Binary.xy g).1+1*(Binary.xy g).2).val) = 1 ↔ _
    exact root_eval_one_iff hζ _
  · change ζ^((1*(Binary.xy g).1+(-c.val)*(Binary.xy g).2).val) = 1 ↔ _
    exact root_eval_one_iff hζ _

theorem chartVector_mem_iff (i j : Chart n) :
    chartVector i ∈ directionLine j ↔ i = j := by
  rcases i with c|c <;> rcases j with d|d
  · change ((1,c) : ZMod n × ZMod n) ∈ slopeLine d ↔ _
    rw [mem_slope]
    simp
  · change ((1,c) : ZMod n × ZMod n) ∈ verticalLine d.val ↔ _
    rw [mem_vertical]
    constructor
    · intro he
      exact False.elim (d.property (isUnit_iff_exists_inv.2 ⟨c,he.symm⟩))
    · intro he
      cases he
  · change ((c.val,1) : ZMod n × ZMod n) ∈ slopeLine d ↔ _
    rw [mem_slope]
    constructor
    · intro he
      exact False.elim (c.property (isUnit_iff_exists_inv.2 ⟨d,(mul_comm c.val d).trans he.symm⟩))
    · intro he
      cases he
  · change ((c.val,1) : ZMod n × ZMod n) ∈ verticalLine d.val ↔ _
    rw [mem_vertical, mul_one]
    constructor
    · intro he
      exact congrArg Sum.inr (Subtype.ext he)
    · intro he
      exact congrArg Subtype.val (Sum.inr.inj he)

theorem chartChar_on_word {ζ : R} (hζ : IsPrimitiveRoot ζ n) (i j : Chart n) :
    chartChar hζ.pow_eq_one j (Binary.P n (chartWord i)) = 1 ↔ i=j := by
  rw [chartChar_one_iff_mem hζ, chartWord_xy, chartVector_mem_iff]

theorem chartChar_slope_Y {ζ : R} (hζ : ζ^n=1) (c : ZMod n) :
    chartChar hζ (Sum.inl c) (Binary.Y n) = ζ := by
  change torusChar hζ (-c) 1 (Binary.Y n) = ζ
  rw [torusChar_Y, root_pow_val_one hζ]

theorem chartChar_vertical_X {ζ : R} (hζ : ζ^n=1) (c : {c : ZMod n // ¬ IsUnit c}) :
    chartChar hζ (Sum.inr c) (Binary.X n) = ζ := by
  change torusChar hζ 1 (-c.val) (Binary.X n) = ζ
  rw [torusChar_X, root_pow_val_one hζ]

end BurnsideRankTwo
