module

public import Erdos160.Iteration
public import Erdos160.BohrRegularity
/-!
# From a concrete one-step lemma on regular Bohr sets to the iteration

The unresolved implication is the existence of the two outcomes in
`AnalyticStep`, not the iteration itself. This interface uses genuine
Bohr neighbourhoods in odd cyclic groups. Their size is controlled by
`Erdos160.bohr_absolute_volume` and `Erdos160.bohr_relative_volume`,
with exponent twice the number of characters. This factor is included
in the logarithmic radius cost.

The constants are slack parameters chosen to convert an integer-scale
step at m = ⌈L⌉ into the real-scale iteration. They are not optimized.
-/

@[expose] public section

namespace E160.Audit

open Finset Real Erdos160

noncomputable section

/-- Absorbs the constant rank cost and losses from rounding up. -/
def K : ℝ := 10^44

theorem K_large : 10^16 ≤ K := by norm_num [K]
theorem K_one : 1 ≤ K := by norm_num [K]
theorem K_pos : 0 < K := by norm_num [K]

abbrev Freq (n : ℕ) := Multiplicative (ZMod n) →* ℂ

variable {n : ℕ} [NeZero n]

open scoped Classical in
/-- View the multiplicative Bohr neighbourhood in the additive cycle. -/
def box (Λ : Finset (Freq n)) (ρ : ℝ) : Finset (ZMod n) :=
  (bohr Λ ρ).toFinset.map Multiplicative.ofAdd.symm.toEmbedding

theorem card_box (Λ : Finset (Freq n)) (ρ : ℝ) :
    (box Λ ρ).card = (bohr Λ ρ).ncard := by
  classical
  rw [box, card_map, Set.ncard_eq_toFinset_card']

theorem box_full (ρ : ℝ) : box (∅ : Finset (Freq n)) ρ = univ := by
  apply eq_univ_of_card
  rw [card_box, show bohr (∅ : Finset (Freq n)) ρ = Set.univ by
    ext x; simp [bohr], Set.ncard_univ, Nat.card_eq_fintype_card]
  exact Fintype.card_congr Multiplicative.ofAdd.symm

omit [NeZero n] in
theorem regular_empty : BohrRegular (∅ : Finset (Freq n)) 1 := by
  refine ⟨zero_lt_one, ?_⟩
  intro u _
  have hx (x : ℝ) : bohr (∅ : Finset (Freq n)) x = Set.univ := by ext; simp [bohr]
  rw [hx, hx, sub_self, abs_zero]
  have h := one_le_bohrRank (∅ : Finset (Freq n))
  positivity

/-- The actual neighbourhood data, not an unconstrained size surrogate. -/
structure Region (n : ℕ) [NeZero n] where
  Λ : Finset (Freq n)
  ρ : ℝ
  regular : BohrRegular Λ ρ
  small : ρ ≤ 1

def Region.B (x : Region n) := box x.Λ x.ρ
def Region.d (x : Region n) := bohrRank x.Λ
def Region.r (x : Region n) := K - 2*log x.ρ
def Region.toPatch (x : Region n) (A : Finset (ZMod n)) : Patch n :=
  ⟨A,x.B,x.d,x.r⟩

def certificate (B : Finset (ZMod n)) (d r : ℝ) : Prop :=
  ∃ x : Region n, B = x.B ∧ d = x.d ∧ r = x.r

theorem certificate_full : certificate (univ : Finset (ZMod n)) 1 K := by
  refine ⟨⟨∅,1,regular_empty,le_rfl⟩, (box_full _).symm, ?_, ?_⟩
  · simp [Region.d, bohrRank]
  · simp [Region.r]

theorem Region.r_nonneg (x : Region n) : 0 ≤ x.r := by
  unfold Region.r
  linarith [K_pos, log_nonpos x.regular.1.le x.small]

theorem Region.B_pos (x : Region n) : (0:ℝ) < x.B.card := by
  rw [Region.B, card_box]
  exact bohr_card_pos _ x.regular.1.le

theorem Region.volume (x : Region n) : log n ≤ log x.B.card + x.d*x.r := by
  have hp := x.regular.1
  have hv := bohr_absolute_volume x.Λ hp (x.small.trans (by norm_num))
  rw [← card_box] at hv
  have hgn : Nat.card (Multiplicative (ZMod n)) = n := by
    rw [Nat.card_congr Multiplicative.ofAdd.symm, Nat.card_eq_fintype_card, ZMod.card]
  rw [hgn] at hv
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hl := log_le_log (by positivity) hv
  rw [log_mul (by positivity) hn.ne', log_pow, log_div hp.ne' (by norm_num)] at hl
  push_cast at hl
  have hd : (x.Λ.card:ℝ) ≤ x.d := le_max_right _ _
  have hd' := mul_le_mul_of_nonneg_right hd x.r_nonneg
  have h10 : 2*log 10 ≤ K := by
    have := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)
    linarith [K_large]
  have hh := mul_le_mul_of_nonneg_left h10 (Nat.cast_nonneg x.Λ.card)
  change log n ≤ log (box x.Λ x.ρ).card + x.d*x.r
  unfold Region.r at hd' ⊢
  linarith

def density (A B : Finset (ZMod n)) : ℝ := (A.card : ℝ) / B.card

theorem Region.log_density (x : Region n) {A : Finset (ZMod n)} (ha : A.Nonempty) :
    log (density A x.B) = -(x.toPatch A).loss := by
  have h : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ha
  rw [density, log_div h.ne' x.B_pos.ne']
  simp [Patch.loss, Region.toPatch]

theorem Region.density_pos (x : Region n) {A : Finset (ZMod n)} (ha : A.Nonempty) :
    0 < density A x.B := div_pos (by exact_mod_cast card_pos.mpr ha) x.B_pos

/-- The reciprocal loss of radius in §8 of the reconstruction. -/
def shrink (d m : ℝ) := (10:ℝ)^120 * (d*m)^6

/-- Four cases: initial or low-mass, first high-mass, second, heavy. -/
def Gain (m α α' D : ℝ) : Prop :=
  ((1 + 1/1000000)*α ≤ α' ∧ D ≤ 10^40*m^3) ∨
  ((99/100)*√m*α ≤ α' ∧ D ≤ 10^40*(√m)^7) ∨
  ((99/100)*exp (√m/1000)*α ≤ α' ∧ D ≤ 10^40*(√m)^7*log m) ∨
  ((99/100)*exp (√m*log m/1000)*α ≤ α' ∧ D ≤ 10^40*m^4)

/-- The small-set stopping case or an actual translated subset in a new
regular Bohr neighbourhood. No preservation of the old frequencies is required. -/
def Outcome (m : ℝ) (x : Region n) (A : Finset (ZMod n)) : Prop :=
  (∃ s a : ℝ, 0 < s ∧ s ≤ 1 ∧ 1 ≤ s * shrink x.d m ∧
    (9999/10000)*density A x.B ≤ a ∧
    a^2 * (box x.Λ (s*x.ρ)).card ≤ 4) ∨
  ∃ (y : Region n) (A' : Finset (ZMod n)), A'.Nonempty ∧ A' ⊆ y.B ∧
    (∃ z, ∀ w ∈ A', w+z ∈ A) ∧ x.ρ ≤ y.ρ * shrink x.d m ∧
    Gain m (density A x.B) (density A' y.B) (y.d-x.d)

/-- Remaining mathematical obligation, uniformly on odd cyclic groups.
The only integer parameter m has a lower threshold and an initial-density
condition. d ≤ m^8 restricts to the ranks actually needed. -/
def AnalyticStep : Prop :=
  ∀ (n : ℕ) [NeZero n], Odd n → ∀ (x : Region n) (A : Finset (ZMod n)) (m : ℕ),
  A.Nonempty → A ⊆ x.B → ThreeAPFree (A : Set (ZMod n)) →
  (10:ℝ)^16 ≤ m → log (2 / density A x.B) ≤ m → x.d ≤ (m : ℝ)^8 →
  Outcome m x A

/-- Round up the continuous scale and bound the local rank. -/
theorem rank_cap {L d : ℝ} (hL : K ≤ L)
    (hd : d ≤ K*(√L)^7*(1+K*L)) : d ≤ L^8 := by
  have hL₁ := K_one.trans hL
  have hL₀ : 0 ≤ L := by linarith
  have hkl : 1 + K*L ≤ L^3 := by
    have hl2 : 2 ≤ L := by linarith [K_large]
    have hsq := one_le_pow₀ (n := 2) hL₁
    have h1 := mul_le_mul_of_nonneg_right hl2 (sq_nonneg L)
    nlinarith [mul_le_mul_of_nonneg_right hL hL₀]
  have hL4 : (√L)^7 ≤ L^4 := by
    refine (pow_le_pow_right₀ (one_le_sqrt.mpr hL₁) (by decide : 7 ≤ 8)).trans ?_
    rw [show 8 = 2*4 by decide, pow_mul, sq_sqrt hL₀]
  have hk := K_pos
  calc d ≤ K*(√L)^7*(1+K*L) := hd
       _ ≤ L*L^4*L^3 := by gcongr
       _ = _ := by ring

/-- Uniform logarithmic radius budget. The term 2 log 5 is reserved for
the weaker relative volume inequality in the stopping case. -/
theorem shrink_cost {d L m : ℝ} (hL : K ≤ L) (hm : L ≤ m) (hm' : m ≤ 2*L)
    (hd : 1 ≤ d) (hd' : d ≤ L^8) : 2 * (log (shrink d m) + log 5) ≤ K * logScale L := by
  have hL₁ := K_one.trans hL
  have hL₀ : 0 < L := by linarith
  have hm₀ : 0 < m := hL₀.trans_le hm
  have hd₀ : 0 < d := by linarith
  have hlog := log_le_log hd₀ hd'
  rw [log_pow] at hlog
  have hmL := log_le_log hm₀ hm'
  rw [log_mul (by norm_num) hL₀.ne'] at hmL
  have h10 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)
  have h5 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)
  have h2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have h0 := log_nonneg hL₁
  have hK := mul_le_mul_of_nonneg_right K_large h0
  rw [shrink, log_mul (by positivity) (by positivity), log_pow, log_pow,
    log_mul hd₀.ne' hm₀.ne', logScale]
  push_cast at hlog ⊢
  linarith [K_large]

theorem ceil_bounds {L : ℝ} (hL : K ≤ L) :
    L ≤ (⌈L⌉₊:ℝ) ∧ (⌈L⌉₊:ℝ) ≤ 2*L := by
  have h := K_one.trans hL
  exact ⟨Nat.le_ceil L, (Nat.ceil_lt_add_one (by linarith : 0 ≤ L)).le.trans (by linarith)⟩

theorem shrink_pos {d m : ℝ} (hd : 1 ≤ d) (hm : 1 ≤ m) : 0 < shrink d m := by
  unfold shrink
  positivity

theorem radius_step {x y : Region n} {L m : ℝ} (hL : K ≤ L) (hm : L ≤ m)
    (hm' : m ≤ 2*L) (hd : x.d ≤ L^8) (hs : x.ρ ≤ y.ρ * shrink x.d m) :
    y.r ≤ x.r + K*logScale L := by
  have hx : 1 ≤ x.d := one_le_bohrRank _
  have h0 := shrink_pos hx ((K_one.trans hL).trans hm)
  have hh := log_le_log x.regular.1 hs
  rw [log_mul y.regular.1.ne' h0.ne'] at hh
  unfold Region.r
  linarith [shrink_cost hL hm hm' hx hd, log_nonneg (by norm_num : (1:ℝ) ≤ 5)]

/-- The final shrink is paid just once. The proof uses the actual cardinality
and the 2#Λ exponent from BohrRegularity, rather than assuming a terminal bound. -/
theorem terminal {x : Region n} {A : Finset (ZMod n)} {L m s a : ℝ}
    (hL : K ≤ L) (hm : L ≤ m) (hm' : m ≤ 2*L) (hd : x.d ≤ L^8) (ha : A.Nonempty)
    (hs : 0 < s) (hs' : s ≤ 1) (hsb : 1 ≤ s * shrink x.d m)
    (hk : (9999/10000)*density A x.B ≤ a)
    (hc : a^2 * (box x.Λ (s*x.ρ)).card ≤ 4) :
    Stop K (logScale L) (x.toPatch A) := by
  have hx : 1 ≤ x.d := one_le_bohrRank _
  have h0 := shrink_pos hx ((K_one.trans hL).trans hm)
  have hshr := log_nonneg hsb
  rw [log_mul hs.ne' h0.ne'] at hshr
  have hcost : 2*(log 5-log s) ≤ K*logScale L := by
    linarith [shrink_cost hL hm hm' hx hd]
  have hsle := log_nonpos hs.le hs'
  have hc' : (x.Λ.card:ℝ) ≤ x.d := le_max_right _ _
  have h5 := log_nonneg (by norm_num : (1:ℝ) ≤ 5)
  have hdim := mul_le_mul_of_nonneg_right hc' (by linarith : 0 ≤ 2*(log 5-log s))
  have hdC := mul_le_mul_of_nonneg_left hcost (show 0 ≤ x.d by linarith)
  have hv := bohr_relative_volume x.Λ x.regular.1 hs hs'
  rw [← card_box, ← card_box] at hv
  change (s/5)^(2*x.Λ.card)*(x.B.card:ℝ) ≤ _ at hv
  have hk' : density A x.B / 2 ≤ a := by linarith [x.density_pos ha]
  have hk'' := pow_le_pow_left₀ (show 0 ≤ density A x.B / 2 by
    have := x.density_pos ha; positivity) hk' 2
  have hstop : (density A x.B/2)^2 * ((s/5)^(2*x.Λ.card)*(x.B.card:ℝ)) ≤ 4 := by
    refine le_trans ?_ hc
    exact mul_le_mul hk'' hv (by positivity) (by positivity)
  have hα := x.density_pos ha
  have hb := x.B_pos
  have hl := log_le_log (by positivity) hstop
  rw [log_mul (by positivity) (by positivity), log_pow, log_div hα.ne' (by norm_num),
    x.log_density ha, log_mul (by positivity) hb.ne', log_pow, log_div hs.ne' (by norm_num)] at hl
  push_cast at hl
  change log x.B.card ≤ 2*(x.toPatch A).loss + K + x.d*K*logScale L
  linarith [K_large, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

/-- Convert the four concrete outcomes (including rounding m upward)
to a uniform weighted-gain inequality. -/
theorem gain_step {L m α α' D : ℝ} (hL : K ≤ L) (hm : L ≤ m) (hm' : m ≤ 2*L)
    (ha : 0 < α) (h : Gain m α α' D) :
    1 ≤ K*(log α' - log α) ∧
    Regime K (√L) (logScale L) (K*(log α' - log α)) D := by
  have hL₁ := K_one.trans hL
  have hL₀ : 0 < L := by linarith
  have hm₀ : 0 < m := hL₀.trans_le hm
  have hml := log_le_log hL₀ hm
  have hlog : 1/2 ≤ log L := by
    have hu := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    have hv := log_le_log (by norm_num : (0:ℝ) < 2) (by linarith [K_large] : 2 ≤ L)
    norm_num at hu
    linarith
  have hlog' : log m ≤ 4*logScale L := by
    have := log_le_log hm₀ hm'
    rw [log_mul (by norm_num) hL₀.ne'] at this
    unfold logScale
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hml' : 0 ≤ log m := by linarith
  have ht := sqrt_le_sqrt hm
  have ht' : √m ≤ 2 * √L := by
    apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt hm₀.le, mul_pow, sq_sqrt hL₀.le]
    linarith
  have hth : 1000 ≤ √L := by
    apply (le_sqrt (by norm_num) hL₀.le).mpr
    linarith [K_large]
  have htp : 0 < √L := by linarith
  have hS : 1 ≤ logScale L := (scales hL₁).2.1
  have hlo : -(1/50:ℝ) ≤ log (99/100) := by
    have := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 99/100)
    norm_num at this
    linarith
  rcases h with ⟨hg,hd⟩ | ⟨hg,hd⟩ | ⟨hg,hd⟩ | ⟨hg,hd⟩
  · have hh := log_le_log (by positivity) hg
    rw [log_mul (by norm_num) ha.ne'] at hh
    have hlog1 := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 1+1/1000000)
    norm_num at hlog1
    have hgain : (1:ℝ)/2000000 ≤ log α' - log α := by linarith
    refine ⟨?_, Or.inl ?_⟩
    · exact le_trans (by norm_num [K] : 1 ≤ K * (1/2000000))
        (mul_le_mul_of_nonneg_left hgain K_pos.le)
    · calc D ≤ 10^40*m^3 := hd
           _ ≤ 10^40*(2*L)^3 := by gcongr
           _ = (10^40*8) * (√L)^6 := by
             rw [show (√L)^6 = ((√L)^2)^3 by ring, sq_sqrt hL₀.le]; ring
           _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [K]) (by positivity)
  · have hh := log_le_log (by positivity) hg
    rw [log_mul (by positivity) ha.ne', log_mul (by norm_num) (by positivity),
        log_sqrt hm₀.le] at hh
    have hgain : logScale L / 10 ≤ log α' - log α := by unfold logScale; linarith
    have hh' : logScale L ≤ K*(log α' - log α) := by
      calc logScale L = 10*(logScale L/10) := by ring
           _ ≤ _ := mul_le_mul (by norm_num [K]) hgain (by linarith) K_pos.le
    refine ⟨hS.trans hh', Or.inr (Or.inl ⟨hh', ?_⟩)⟩
    calc D ≤ 10^40*(√m)^7 := hd
         _ ≤ 10^40*(2*√L)^7 := by gcongr
         _ = (10^40*128)*(√L)^7 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [K]) (by positivity)
  · have hh := log_le_log (by positivity) hg
    rw [log_mul (by positivity) ha.ne', log_mul (by norm_num) (by positivity), log_exp] at hh
    have hgain : √L / 2000 ≤ log α' - log α := by linarith
    have hh' : √L ≤ K*(log α' - log α) := by
      calc √L = 2000*(√L/2000) := by ring
           _ ≤ _ := mul_le_mul (by norm_num [K]) hgain (by positivity) K_pos.le
    refine ⟨by linarith, Or.inr (Or.inr (Or.inl ⟨hh', ?_⟩))⟩
    calc D ≤ 10^40*(√m)^7*log m := hd
         _ ≤ 10^40*(2*√L)^7*(4*logScale L) := by gcongr
         _ = (10^40*512)*((√L)^7*logScale L) := by ring
         _ ≤ K*((√L)^7*logScale L) :=
           mul_le_mul_of_nonneg_right (by norm_num [K]) (by positivity)
         _ = _ := by ring
  · have hh := log_le_log (by positivity) hg
    rw [log_mul (by positivity) ha.ne', log_mul (by norm_num) (by positivity), log_exp] at hh
    have hmprod : √L*log L ≤ √m*log m :=
      mul_le_mul ht hml (by linarith) (sqrt_nonneg _)
    have hgain : √L * logScale L / 5000 ≤ log α' - log α := by
      have hh₀ := mul_le_mul_of_nonneg_left hlog htp.le
      unfold logScale
      linarith
    have hh' : √L*logScale L ≤ K*(log α' - log α) := by
      calc √L*logScale L = 5000*(√L*logScale L/5000) := by ring
           _ ≤ _ := mul_le_mul (by norm_num [K]) hgain (by positivity) K_pos.le
    refine ⟨(one_le_mul_of_one_le_of_one_le (by linarith) hS).trans hh',
      Or.inr (Or.inr (Or.inr ⟨hh', ?_⟩))⟩
    calc D ≤ 10^40*m^4 := hd
         _ ≤ 10^40*(2*L)^4 := by gcongr
         _ = (10^40*16)*(√L)^8 := by
           rw [show (√L)^8 = ((√L)^2)^4 by ring, sq_sqrt hL₀.le]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [K]) (by positivity)

omit [NeZero n] in
theorem free_translate {A A' : Finset (ZMod n)} {z : ZMod n}
    (h : ThreeAPFree (A : Set (ZMod n))) (h' : ∀ w ∈ A', w+z ∈ A) :
    ThreeAPFree (A' : Set (ZMod n)) := by
  intro i hi j hj k hk he
  have he' : (i+z)+(k+z) = (j+z)+(j+z) := by
    rw [add_add_add_comm i z k z, he, add_add_add_comm j j z z]
  exact add_right_cancel (h (h' i hi) (h' j hj) (h' k hk) he')

/-- All the iteration obligations follow from the concrete one-step lemma.
The construction is explicit; it does not select an arbitrary theory. -/
def theory (hn : Odd n) (H : AnalyticStep) : LocalTheory n K where
  regular := certificate
  whole := certificate_full
  volume := by
    rintro ⟨A,B,d,r⟩ hx
    obtain ⟨⟨x,hB,hd,hr⟩, _⟩ := hx
    change B = x.B at hB
    change d = x.d at hd
    change r = x.r at hr
    subst B d r
    exact x.volume
  step := by
    rintro L ⟨A,B,d,r⟩ hL hx hcost hrank
    obtain ⟨⟨x,hB,hd,hr⟩, _, _, ha, hab, hf⟩ := hx
    change B = x.B at hB
    change d = x.d at hd
    change r = x.r at hr
    subst B d r
    change K + (x.toPatch A).loss ≤ L at hcost
    have hrank' : x.d ≤ L^8 := rank_cap hL hrank
    obtain ⟨hm,hm'⟩ := ceil_bounds hL
    have hα := x.density_pos ha
    have hmin : log (2 / density A x.B) ≤ (⌈L⌉₊:ℝ) := by
      rw [log_div (by norm_num) hα.ne', x.log_density ha]
      linarith [K_large, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    have hdim : x.d ≤ (⌈L⌉₊:ℝ)^8 :=
      hrank'.trans (pow_le_pow_left₀ (K_pos.le.trans hL) hm _)
    rcases H n hn x A ⌈L⌉₊ ha hab hf ((K_large.trans hL).trans hm) hmin hdim with
      ⟨s,a,hs,hs',hsb,hk,hc⟩ | ⟨y,A',ha',hab',⟨z,hz⟩,hy,hg⟩
    · exact Or.inl (terminal hL hm hm' hrank' ha hs hs' hsb hk hc)
    · have hgain := gain_step hL hm hm' hα hg
      rw [x.log_density ha, y.log_density ha',
          show -(y.toPatch A').loss - -(x.toPatch A).loss =
            (x.toPatch A).loss - (y.toPatch A').loss by ring] at hgain
      exact Or.inr ⟨y.toPatch A',
        ⟨⟨y,rfl,rfl,rfl⟩, one_le_bohrRank _, y.r_nonneg, ha', hab', free_translate hf hz⟩,
        hgain.1, radius_step hL hm hm' hrank' hy, hgain.2⟩

theorem increment_of_step (H : AnalyticStep) : IncrementInput :=
  ⟨K,K_one,fun _ _ hn => ⟨theory hn H⟩⟩

/-- This is conditional on `AnalyticStep`, not a proof of that premise. -/
theorem roth_of_step (H : AnalyticStep) : RothExponent (2 / 11) :=
  roth_of_increment (increment_of_step H)

/-- This is conditional on `AnalyticStep`, not a proof of that premise. -/
theorem colour_of_step (H : AnalyticStep) : ColourExponent (2 / 11) :=
  transfer_two_elevenths (roth_of_step H)

end

end E160.Audit

