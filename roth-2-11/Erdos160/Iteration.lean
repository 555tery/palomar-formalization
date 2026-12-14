module

public import Erdos160.Transfer
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.GCongr

/-!
# Erdős 160: what would suffice for the 2/11 exponent

This file proves a reduction. The unproved local analytic input is a single
uniform dichotomy on finite cyclic groups (`LocalTheory` and `IncrementInput`).
It is not postulated as an axiom. The iteration, rank and radius accounting,
cyclic embedding, inversion of the exponent, and transfer are proved here.

Notation: `L = C + log(1/α₀)`, `t = √L`, `T = 1 + (log L)/4`. Using this
smooth version of log L gives `1 ≤ T` and `T² ≤ t` for all L ≥ 1.
-/

@[expose] public section

namespace E160

open Finset Filter Real

noncomputable section

/-- A translated set A inside its current neighbourhood B, with rank d and
a logarithmic radius cost r (including the absolute volume constant). -/
structure Patch (n : ℕ) where
  A : Finset (ZMod n)
  B : Finset (ZMod n)
  d : ℝ
  r : ℝ

variable {n : ℕ}

def Patch.loss (x : Patch n) : ℝ := log x.B.card - log x.A.card

def Patch.Valid (x : Patch n) (R : Finset (ZMod n) → ℝ → ℝ → Prop) : Prop :=
  R x.B x.d x.r ∧ 1 ≤ x.d ∧ 0 ≤ x.r ∧ x.A.Nonempty ∧ x.A ⊆ x.B ∧
  ThreeAPFree (x.A : Set (ZMod n))

theorem Patch.loss_nonneg {x : Patch n} {R} (hx : x.Valid R) : 0 ≤ x.loss := by
  obtain ⟨_, _, _, ha, hab, _⟩ := hx
  have ha' : 0 < (x.A.card : ℝ) := by exact_mod_cast card_pos.mpr ha
  exact sub_nonneg.mpr (log_le_log ha' (by exact_mod_cast card_le_card hab))

def logScale (L : ℝ) : ℝ := 1 + log L / 4

theorem scales {L : ℝ} (hL : 1 ≤ L) :
    1 ≤ √L ∧ 1 ≤ logScale L ∧ logScale L ^ 2 ≤ √L := by
  have hL' : 0 < L := by linarith
  have hT : 1 ≤ logScale L := by unfold logScale; linarith [log_nonneg hL]
  have h := log_le_sub_one_of_pos (sqrt_pos_of_pos (sqrt_pos_of_pos hL'))
  rw [log_sqrt (sqrt_nonneg _), log_sqrt hL'.le] at h
  have h' : logScale L ≤ √(√L) := by unfold logScale; linarith
  refine ⟨one_le_sqrt.mpr hL, hT, ?_⟩
  exact (le_sqrt (by linarith : 0 ≤ logScale L) (sqrt_nonneg _)).mp h'

/-- The four rank-cost regimes. The first includes a step adding no rank.
Here g = C log(α_new / α_old). -/
def Regime (C t T g D : ℝ) : Prop :=
    D ≤ C*t^6 ∨
    (T ≤ g ∧ D ≤ C*t^7) ∨
    (t ≤ g ∧ D ≤ C*t^7*T) ∨
    (t*T ≤ g ∧ D ≤ C*t^8)

theorem weighted_rank {C t T g D : ℝ} (hC : 1 ≤ C) (ht : 1 ≤ t)
    (hT : 1 ≤ T) (hTt : T^2 ≤ t) (hg : 1 ≤ g) (h : Regime C t T g D) :
    D*T ≤ C*t^7*g := by
  have hC' : 0 ≤ C := by linarith
  have ht' : 0 ≤ t := by linarith
  have hT' : 0 ≤ T := by linarith
  rcases h with h | ⟨hg', h⟩ | ⟨hg', h⟩ | ⟨hg', h⟩
  · have hTt' : T ≤ t := by nlinarith
    calc D*T ≤ C*t^6*t := (mul_le_mul_of_nonneg_right h hT').trans
                            (mul_le_mul_of_nonneg_left hTt' (by positivity))
         _ = C*t^7*1 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)
  · exact (mul_le_mul_of_nonneg_right h hT').trans
      (mul_le_mul_of_nonneg_left hg' (by positivity))
  · calc D*T ≤ C*t^7*T*T := mul_le_mul_of_nonneg_right h hT'
         _ = C*t^7*T^2 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (hTt.trans hg') (by positivity)
  · calc D*T ≤ C*t^8*T := mul_le_mul_of_nonneg_right h hT'
         _ = C*t^7*(t*T) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hg' (by positivity)

/-- The stopping test incorporates one possible final shrink of B: the
term C*d*T pays for that last shrink. -/
def Stop (C T : ℝ) (x : Patch n) : Prop :=
  log x.B.card ≤ 2*x.loss + C + x.d*C*T

/-- The analytic task. A proof must supply actual regular neighbourhoods,
a volume estimate and a local density increment, not a bound for h or r₃.
The current rank is restricted to the range reached by the iteration. -/
structure LocalTheory (n : ℕ) [NeZero n] (C : ℝ) where
  regular : Finset (ZMod n) → ℝ → ℝ → Prop
  whole : regular univ 1 C
  volume : ∀ x : Patch n, x.Valid regular → log n ≤ log x.B.card + x.d*x.r
  step : ∀ (L : ℝ) (x : Patch n), C ≤ L → x.Valid regular → C + x.loss ≤ L →
    x.d ≤ C*(√L)^7*(1+C*L) →
    Stop C (logScale L) x ∨
    ∃ y : Patch n, y.Valid regular ∧
      1 ≤ C*(x.loss - y.loss) ∧
      y.r ≤ x.r + C*logScale L ∧
      Regime C (√L) (logScale L) (C*(x.loss-y.loss)) (y.d-x.d)

/-- All constants must be uniform in n and in the starting set. -/
def IncrementInput : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) [NeZero n], Odd n → Nonempty (LocalTheory n C)

def totalFactor (C : ℝ) : ℝ := 2 + 6*C^4

/-- Rank times accumulated log radius, with the log-scale cost cancelled
rather than discarded. This is the numerical origin of the exponent 11/2. -/
theorem endgame {C t T d r u : ℝ} (hC : 1 ≤ C) (ht : 1 ≤ t) (_hT : 1 ≤ T)
    (hd : 1 ≤ d) (hu : 0 ≤ u) (hu' : u ≤ C*t^2)
    (hD : d*T ≤ C*t^7*(1+u)) (hR : r ≤ C*T*(1+u)) :
    2*t^2 + d*(r+C*T) ≤ totalFactor C * t^11 := by
  have hC' : 0 ≤ C := by linarith
  have ht' : 0 ≤ t := by linarith
  have hd' : 0 ≤ d := by linarith
  have hCT : 1 ≤ C*t^2 := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ ht)
  have ha : 1+u ≤ 2*C*t^2 := by linarith
  have hb : 2+u ≤ 3*C*t^2 := by linarith
  have hc : t^2 ≤ t^11 := pow_le_pow_right₀ ht (by decide)
  have hprod : d*(r+C*T) ≤ 6*C^4*t^11 := by
    calc d*(r+C*T) ≤ d*(C*T*(1+u)+C*T) :=
            mul_le_mul_of_nonneg_left (by linarith) hd'
         _ = d*T*(C*(2+u)) := by ring
         _ ≤ C*t^7*(1+u)*(C*(2+u)) := mul_le_mul_of_nonneg_right hD (by positivity)
         _ ≤ C*t^7*(2*C*t^2)*(C*(3*C*t^2)) := by gcongr
         _ = _ := by ring
  unfold totalFactor
  linarith

/-- Existence of a terminal stage is not assumed. Otherwise one could
perform arbitrarily many steps, but every step costs at least one unit of
the finite logarithmic density budget C*L. -/
theorem cyclic_bound [NeZero n] {C : ℝ} (hC : 1 ≤ C) (H : LocalTheory n C)
    (A : Finset (ZMod n)) (ha : A.Nonempty) (hf : ThreeAPFree (A : Set (ZMod n))) :
    log n ≤ totalFactor C * (√(C + (log n - log A.card))) ^ 11 := by
  let x₀ : Patch n := ⟨A, univ, 1, C⟩
  have hx₀ : x₀.Valid H.regular :=
    ⟨H.whole, le_rfl, le_trans zero_le_one hC, ha, subset_univ _, hf⟩
  have heq : x₀.loss = log n - log A.card := by
    simp [Patch.loss, x₀, ZMod.card]
  let L := C + x₀.loss
  let t := √L
  let T := logScale L
  let u := fun x : Patch n => C * (x₀.loss - x.loss)
  have hC' : 0 < C := by linarith
  have hCL : C ≤ L := le_add_of_nonneg_right (Patch.loss_nonneg hx₀)
  have hL : 1 ≤ L := hC.trans hCL
  obtain ⟨ht, hT, htT⟩ := scales hL
  change 1 ≤ t at ht
  change 1 ≤ T at hT
  change T ^ 2 ≤ t at htT
  have ht2 : t^2 = L := sq_sqrt (by linarith)
  have hbudget : ∀ x : Patch n, x.Valid H.regular → u x ≤ C*t^2 := by
    intro x hx
    unfold u
    rw [ht2]
    apply mul_le_mul_of_nonneg_left _ hC'.le
    unfold L
    linarith [Patch.loss_nonneg hx]
  rw [← heq]
  change log n ≤ totalFactor C * t^11
  by_contra! hbad
  have every (i : ℕ) : ∃ x : Patch n, x.Valid H.regular ∧ (i : ℝ) ≤ u x ∧
      x.d*T ≤ C*t^7*(1+u x) ∧ x.r ≤ C*T*(1+u x) := by
    induction i with
    | zero =>
      have hu₀ : u x₀ = 0 := by simp [u]
      refine ⟨x₀, hx₀, by simp [hu₀], ?_, ?_⟩
      · change 1*T ≤ C*t^7*(1+u x₀)
        rw [hu₀, add_zero, one_mul, mul_one]
        have hsl : T ≤ t := by
          change T ^ 2 ≤ t at htT
          change 1 ≤ T at hT
          nlinarith
        exact hsl.trans ((le_self_pow₀ ht (by decide : 7 ≠ 0)).trans
          (le_mul_of_one_le_left (by positivity) hC))
      · change C ≤ C*T*(1+u x₀)
        rw [hu₀, add_zero, mul_one]
        exact le_mul_of_one_le_right hC'.le hT
    | succ i ih =>
      obtain ⟨x, hx, hi, hD, hR⟩ := ih
      have hu : 0 ≤ u x := (Nat.cast_nonneg i).trans hi
      have hu' := hbudget x hx
      have hxloss : x.loss ≤ x₀.loss :=
        sub_nonneg.mp (nonneg_of_mul_nonneg_right hu hC')
      have hxl : C + x.loss ≤ L := add_le_add_right hxloss C
      have hd : 1 ≤ x.d := hx.2.1
      have hrank : x.d ≤ C*t^7*(1+C*L) := by
        have hdu := le_mul_of_one_le_right (show 0 ≤ x.d by linarith) hT
        rw [ht2] at hu'
        exact (hdu.trans hD).trans
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      rcases H.step L x hCL hx hxl hrank with stop | ⟨y, hy, hg, hr, hreg⟩
      · exfalso
        have hvol := H.volume x hx
        have hstop : log x.B.card ≤ 2*x.loss + C + x.d*C*T := stop
        have hx2 : 2*x.loss + C ≤ 2*t^2 := by rw [ht2]; unfold L; linarith
        have hend := endgame hC ht hT hd hu hu' hD hR
        linarith
      · let g := C*(x.loss-y.loss)
        have hgain : u y = u x + g := by unfold u g; ring
        have hg' : 1 ≤ g := hg
        have hr' : y.r ≤ x.r + C*T := hr
        have hw : (y.d-x.d)*T ≤ C*t^7*g := weighted_rank hC ht hT htT hg hreg
        have hCT : 0 ≤ C*T := mul_nonneg hC'.le (by exact le_trans zero_le_one hT)
        refine ⟨y, hy, ?_, ?_, ?_⟩
        · rw [Nat.cast_succ, hgain]
          linarith
        · rw [hgain]
          linarith
        · rw [hgain]
          linarith [mul_le_mul_of_nonneg_left hg' hCT]
  obtain ⟨k, hk⟩ := exists_nat_gt (C*t^2)
  obtain ⟨x, hx, hi, _⟩ := every k
  exact not_lt_of_ge (hi.trans (hbudget x hx)) hk

/-- Casting the usual Roth interval into a cycle of odd order 2N+1 is
injective, and even the pair sums never wrap around. -/
theorem embed {N : ℕ} (a : Finset ℕ) (ha : a ⊆ range N)
    (hf : ThreeAPFree (a : Set ℕ)) :
    ∃ b : Finset (ZMod (2*N+1)), b.card = a.card ∧
        ThreeAPFree (b : Set (ZMod (2*N+1))) := by
  let f : ℕ → ZMod (2*N+1) := Nat.cast
  have hh : ∀ i ∈ a, i < N := fun i hi => mem_range.mp (ha hi)
  have he : ∀ i j : ℕ, i < 2*N+1 → j < 2*N+1 → f i = f j → i = j := by
    intro i j hi hj eq
    have hz := congrArg ZMod.val eq
    unfold f at hz
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hz
    exact hz
  refine ⟨a.image f, card_image_of_injOn ?_, ?_⟩
  · intro i hi j hj
    exact he i j (by have := hh i hi; omega) (by have := hh j hj; omega)
  · intro x hx y hy z hz hsum
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hz
    have hi' := hh i hi
    have hj' := hh j hj
    have hk' := hh k hk
    have eq : i+k = j+j := by
      apply he _ _ (by omega) (by omega)
      simpa only [f, Nat.cast_add] using hsum
    exact congrArg f (hf hi hj hk eq)

/-- Inverting the 11/2 power gives exactly 2/11, not a smaller exponent
and not one with a hidden logarithmic loss. -/
theorem root_eleven {C t z : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z)
    (h : z ≤ totalFactor C * t^11) :
    z ^ ((2:ℝ)/11) ≤ totalFactor C ^ ((2:ℝ)/11) * t^2 := by
  have hK : 0 ≤ totalFactor C := by unfold totalFactor; positivity
  have hi := rpow_le_rpow hz h (show (0:ℝ) ≤ 2/11 by norm_num)
  rw [mul_rpow hK (by positivity), ← rpow_natCast_mul ht 11,
      show (↑(11:ℕ):ℝ)*((2:ℝ)/11) = ↑(2:ℕ) by norm_num,
      rpow_natCast] at hi
  exact hi

theorem finite_roth {C : ℝ} (hC : 1 ≤ C) (N : ℕ) (hN : 1 ≤ N)
    (H : LocalTheory (2*N+1) C) (hpos : 0 < rothNumberNat N) :
    (log N) ^ ((2:ℝ)/11) ≤ totalFactor C ^ ((2:ℝ)/11) *
      (C + log 3 + (log N - log (rothNumberNat N))) := by
  obtain ⟨a, ha, hac, hf⟩ := rothNumberNat_spec N
  obtain ⟨b, hb, hbf⟩ := embed a ha hf
  have hb' : b.card = rothNumberNat N := hb.trans hac
  have hbn : b.Nonempty := card_pos.mp (by rw [hb']; exact hpos)
  have hcard : b.card ≤ 2*N+1 := by
    rw [hb']
    exact (rothNumberNat_le N).trans (by omega)
  have hbpos : (0 : ℝ) < b.card := by exact_mod_cast card_pos.mpr hbn
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hmpos : (0 : ℝ) < ↑(2*N+1 : ℕ) := by positivity
  have hmono := log_le_log hbpos (show (b.card : ℝ) ≤ ↑(2*N+1 : ℕ) by exact_mod_cast hcard)
  have hL : 0 ≤ C + (log ↑(2*N+1 : ℕ) - log b.card) := by linarith
  have hiz : log N ≤ log ↑(2*N+1 : ℕ) :=
    log_le_log hNpos (by exact_mod_cast (show N ≤ 2*N+1 by omega))
  have hi := root_eleven (sqrt_nonneg _) (log_natCast_nonneg N)
    (hiz.trans (cyclic_bound hC H b hbn hbf))
  rw [sq_sqrt hL, hb'] at hi
  have hcap : (↑(2*N+1 : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by
    exact_mod_cast (show 2*N+1 ≤ 3*N by omega)
  have hlog := log_le_log hmpos hcap
  rw [log_mul (by norm_num) hNpos.ne'] at hlog
  refine hi.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · linarith
  · unfold totalFactor
    positivity

/-- If the local dichotomy is supplied uniformly on all odd cycles, its
consequence for ordinary integer intervals is the claimed Roth exponent. -/
theorem roth_of_increment (H : IncrementInput) : RothExponent (2 / 11) := by
  obtain ⟨C, hC, hlocal⟩ := H
  let M := totalFactor C ^ ((2:ℝ)/11)
  let r : ℝ := 2/11
  have hr : 0 < r := by unfold r; norm_num
  have hM : 0 < M := by unfold M totalFactor; positivity
  have hm : 0 < 2*M := by positivity
  have htend : Tendsto (fun n : ℕ => log (n : ℝ) ^ r) atTop atTop :=
    (tendsto_rpow_atTop hr).comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨1/(2*M), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),
    htend.eventually (eventually_ge_atTop (2*M*(C + log 3)))] with n hn hlarge
  by_cases hp : 0 < rothNumberNat n
  · have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hpos : (0 : ℝ) < rothNumberNat n := by exact_mod_cast hp
    obtain ⟨hnlocal⟩ := hlocal (2*n+1) ⟨n, rfl⟩
    let x := log (n : ℝ) ^ r
    have hu : x ≤ M * (C + log 3 + (log n - log (rothNumberNat n))) :=
      finite_roth hC n hn hnlocal hp
    change 2*M*(C + log 3) ≤ x at hlarge
    have hv : 1/(2*M)*x ≤ log n - log (rothNumberNat n) := by
      rw [one_div, inv_mul_le_iff₀ hm]
      linarith
    apply (log_le_log_iff hpos (mul_pos hn' (exp_pos _))).mp
    rw [log_mul hn'.ne' (exp_pos _).ne', log_exp]
    change log (rothNumberNat n) ≤ log n + -(1/(2*M)*x)
    linarith
  · rw [show rothNumberNat n = 0 by omega, Nat.cast_zero]
    positivity

/-- Full logical reduction to the one-step analytic input. -/
theorem colour_of_increment (H : IncrementInput) : ColourExponent (2 / 11) :=
  transfer_two_elevenths (roth_of_increment H)

end

end E160

