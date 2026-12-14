module

public import Erdos160.PhasePolicy
public import Erdos160.PhaseScales
/-!
# Chaining the three regimes

The first two restart budgets are the ceilings of the logarithms of
their individual target energies. This slight over-allocation leaves
the total possible number of expansions below L, even using q rather
than q/20000 as fuel. The terminal regime never expands.
-/

@[expose] public section

noncomputable section

namespace Erdos160.PhasePolicy

open Finset Real

def Q₁ (L : ℕ) : ℕ := ⌈√(L:ℝ)⌉₊
def Q₂ (L : ℕ) : ℕ := ⌈√(L:ℝ) / log L⌉₊
def T₁ (L : ℕ) : ℝ := √(L:ℝ) / 1000
def T₂ (L : ℕ) : ℝ := √(L:ℝ) * log L / 1000
def R₁ (L : ℕ) := exp (T₁ L)
def R₂ (L : ℕ) := exp (T₂ L)
def K₁ (L : ℕ) : ℕ := ⌈T₁ L⌉₊
def K₂ (L : ℕ) : ℕ := ⌈T₂ L⌉₊
def K₃ (L : ℕ) : ℕ := 2*L + 1
def vN (L q : ℕ) : ℝ := 10^9*(L:ℝ)^2/q

variable {L : ℕ}

theorem threshold_lower (hL : (10:ℝ)^16 ≤ L) :
    1 ≤ T₁ L ∧ 1 ≤ T₂ L ∧ 21/20 ≤ R₁ L ∧ 21/20 ≤ R₂ L := by
  obtain ⟨hl,hs,_⟩ := large_log_scales hL
  have ht1 : 1 ≤ T₁ L := by unfold T₁; linarith
  have ht2 : 1 ≤ T₂ L := by
    unfold T₁ at ht1
    unfold T₂
    linarith only [ht1,le_mul_of_one_le_right (sqrt_nonneg (L:ℝ)) hl]
  exact ⟨ht1,ht2,by unfold R₁; linarith [add_one_le_exp (T₁ L)],
    by unfold R₂; linarith [add_one_le_exp (T₂ L)]⟩

theorem exp_le_four {x : ℝ} {K : ℕ} (h : x ≤ K) :
    exp x ≤ (4:ℝ)^K := by
  have h4 : 1 ≤ log 4 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
    linarith [Real.log_two_gt_d9]
  have h' := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) K) h4
  have hc := exp_le_exp.mpr (h.trans h')
  rwa [exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 4)] at hc

theorem exp_le_gain {x e : ℝ} (he : 1 ≤ e) :
    exp x ≤ (4:ℝ)^⌈x⌉₊ * e :=
  (exp_le_four (Nat.le_ceil x)).trans (le_mul_of_one_le_right (by positivity) he)

theorem final_ceiling {a e : ℝ} (ha : 0 < a) (hlog : -log a ≤ 2*(L:ℝ)) (he : 1 ≤ e) :
    1/a < (4:ℝ)^(K₃ L) * e := by
  have hlt : -log a < (K₃ L : ℝ) := by
    unfold K₃
    push_cast
    linarith
  have h := exp_lt_exp.mpr hlt
  rw [exp_neg, exp_log ha, ← one_div] at h
  exact h.trans_le ((exp_le_four (le_refl (K₃ L:ℝ))).trans
    (le_mul_of_one_le_right (by positivity) he))

/-- Each regime requires fewer than L/100 candidate expansion slots. -/
theorem slots (hL : (10:ℝ)^16 ≤ L) :
    (K₁ L:ℝ)*Q₁ L ≤ (L:ℝ)/100 ∧ (K₂ L:ℝ)*Q₂ L ≤ (L:ℝ)/100 := by
  obtain ⟨ht1,ht2,_,_⟩ := threshold_lower hL
  obtain ⟨hl,_,_⟩ := large_log_scales hL
  have hlp : 0 < log L := by linarith
  obtain ⟨_,_,_,hc1,_,hc2,_,_⟩ := phase_ceils hL
  have hk1 : (K₁ L:ℝ) ≤ 2*T₁ L :=
    (Nat.ceil_lt_add_one (by linarith : 0 ≤ T₁ L)).le.trans (by linarith)
  have hk2 : (K₂ L:ℝ) ≤ 2*T₂ L :=
    (Nat.ceil_lt_add_one (by linarith : 0 ≤ T₂ L)).le.trans (by linarith)
  have hs := sq_sqrt (Nat.cast_nonneg (α:=ℝ) L)
  constructor
  · have hh := mul_le_mul hk1 hc1 (Nat.cast_nonneg _) (by linarith)
    unfold T₁ at hh
    exact hh.trans (by linarith only [hs,Nat.cast_nonneg (α:=ℝ) L])
  · have hh := mul_le_mul hk2 hc2 (Nat.cast_nonneg _) (by linarith)
    unfold T₂ at hh
    refine hh.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hlp]
    linarith only [congrArg (fun x => x*log L) hs,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) hlp.le]

theorem total_slots (hL : (10:ℝ)^16 ≤ L) :
    K₁ L * Q₁ L + K₂ L * Q₂ L < L := by
  obtain ⟨h1,h2⟩ := slots hL
  exact_mod_cast (show (K₁ L:ℝ)*Q₁ L + (K₂ L:ℝ)*Q₂ L < (L:ℝ) by linarith)

theorem slot_cost {K q : ℕ} (h : (K:ℝ)*q ≤ (L:ℝ)/100) :
    2*(10*(L:ℝ)*q)*K ≤ (L:ℝ)^2 := by
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) L),
    sq_nonneg (L:ℝ)]

theorem final_cost (hL : (1:ℝ) ≤ L) :
    258*(L:ℝ)^2 + 2*(100000*L)*K₃ L ≤ 10^6*(L:ℝ)^2 := by
  unfold K₃
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α:=ℝ) L),
    sq_nonneg (L:ℝ)]

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Every exit records the full narrow-pair data, with a valid index in
the finite buffer family. The nonheavy exits use exactly the two degrees
specified in the manuscript. -/
inductive Selected (A D : Finset G) (H : ℕ → Finset G) (a : ℝ) (L : ℕ) : Prop where
  | low {i : ℕ} {b : ℝ} {W : Pair G} (hi : i < L) (hb : 199/200 * (21/20) ≤ b)
      (h : Ready A D H a (Q₁ L) (vN L (Q₁ L)) (768*(L:ℝ)^2) (30/Q₁ L) i b W)
  | mid {i : ℕ} {b : ℝ} {W : Pair G} (hi : i < L) (hb : 199/200 * R₁ L ≤ b)
      (h : Ready A D H a (Q₂ L) (vN L (Q₂ L)) (768*(L:ℝ)^2) (30/Q₂ L) i b W)
  | heavy {i : ℕ} {b : ℝ} {W : Pair G} (hi : i < L) (hb : 199/200 * R₂ L ≤ b)
      (h : Ready A D H a 1 (10^6*(L:ℝ)^2) (10^6*(L:ℝ)^2) (1/1000) i b W)

variable [Fintype G] {A D : Finset G} {H : ℕ → Finset G} {a : ℝ}

/-- The complete three-regime loop from an initial ordered pair.
There are no assumptions about later sifts, widths, self-means, budgets,
or the existence of a terminating branch. -/
theorem select (hA : A.Nonempty) (ha : 0 < a)
    (hL : (10:ℝ)^16 ≤ L) (hlog : -log a ≤ 2*(L:ℝ))
    (hbuf : ∀ i < L, H i ⊆ H (i+1) ∧ H (i+1) ⊆ D)
    {x : Pair G} (hx : legal D H 0 x) (hc : cost D x.1 ≤ 256*(L:ℝ)^2)
    (he : 21/20 ≤ mean A a x.1 x.2) : Selected A D H a L := by
  obtain ⟨hq1,hq2,_,_,_,_,hs1,hs2⟩ := phase_ceils hL
  obtain ⟨_,_,hR₁,hR₂⟩ := threshold_lower hL
  have hl : (1:ℝ) ≤ L := by linarith
  have hq₁ : (30000:ℝ) ≤ Q₁ L := by exact_mod_cast hq1
  have hq₂ : (30000:ℝ) ≤ Q₂ L := by exact_mod_cast hq2
  obtain ⟨hslots₁,hslots₂⟩ := slots hL
  have hi := total_slots hL
  have hcost₁ : 256*(L:ℝ)^2 + 2*(10*L*Q₁ L)*K₁ L ≤ 257*(L:ℝ)^2 := by
    linarith only [slot_cost hslots₁]
  have hcost₂ : 257*(L:ℝ)^2 + 2*(10*L*Q₂ L)*K₂ L ≤ 258*(L:ℝ)^2 := by
    linarith only [slot_cost hslots₂]
  have hT₁ : R₁ L ≤ (4:ℝ)^(K₁ L)*(21/20) := exp_le_gain (by norm_num)
  have hT₂ : R₂ L ≤ (4:ℝ)^(K₂ L)*R₁ L := exp_le_gain (by linarith)
  rcases nonheavy_loop hA ha hl hlog hq₁ hs1 (fun j _ hj => hbuf j (by omega))
      hx hc le_rfl he hT₁ (by linarith only [hcost₁,sq_nonneg (L:ℝ)]) with
    ⟨i,b,W,_,hi',hb,hready⟩ | ⟨i,z,_,hi',hz,hcz,hEz⟩
  · exact .low (by omega) hb hready
  · have hc' := hcz.trans hcost₁
    rcases nonheavy_loop hA ha hl hlog hq₂ hs2 (fun j _ hj => hbuf j (by omega))
        hz hc' hR₁ hEz hT₂ (by linarith only [hcost₂,sq_nonneg (L:ℝ)]) with
      ⟨j,b,W,_,hj,hb,hready⟩ | ⟨j,t,_,hj,ht,hct,hEt⟩
    · exact .mid (by omega) hb hready
    · have hlast : j < L := by omega
      obtain ⟨b,W,hb,hready⟩ := heavy_loop hA ha hl hlog (hbuf j hlast).2
        ht (hct.trans hcost₂) (by linarith) hEt (final_ceiling ha hlog (by linarith))
        (final_cost hl)
      exact .heavy hlast hb hready

end Erdos160.PhasePolicy

#print axioms Erdos160.PhasePolicy.total_slots
#print axioms Erdos160.PhasePolicy.select
