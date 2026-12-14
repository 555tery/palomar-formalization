module

public import E160Upper.Digits
public import E160Upper.LocalLabels
public import E160Upper.GeometryGlue
public import E160Upper.BudgetParameters
public import E160Upper.Palette

/-!
# Excluding nested monochromatic pairs in the digit box

For a fixed system the coarse colour records a family plus the distinguishing
labels at each scale. The fine colour records just **one** list and one bin
per coordinate on that list, independently of the scale. In the proof the
selected family is the outer vertex's, the selected list the inner vertex's.
The two vertices need not have chosen the same family. Only the initial
large set of blocks is moderate; the list's eventual hit need not be.
-/

@[expose] public section

namespace E160Upper
open Finset Real
open scoped Classical
noncomputable section

variable {q D k m n S T L F B ℓ : ℕ} {δ C : ℝ}

def boxPoint (x : Fin D → Fin q) : Fin D → ℝ := fun i => (x i).val

def scaledBox (q : ℕ)
    (V : (Fin D → ℝ) →ₗ[ℝ] (Fin m → Fin n → ℝ))
    (W : Fin T → ℝ) (s : Fin T) (x : Fin D → Fin q) (j : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  euclid (fun i => V (boxPoint x) j i / W s)

theorem nested_palette
    (V : Fin S → (Fin D → ℝ) →ₗ[ℝ] (Fin m → Fin n → ℝ))
    (W : Fin T → ℝ) (hk : 0 < k) (hD : 0 < D) (hn : 0 < n)
    (hδ : (1/10000:ℝ) * (1/(k:ℝ)^2) ≤ δ) (hle : δ ≤ 1)
    (hW : ∀ s, 1/(D:ℝ) ≤ W s)
    (hV : ∀ b z j i, (∀ a, |z a| ≤ (q:ℝ)) → |V b z j i| ≤ q*√(D:ℝ))
    (hmix : ∀ h : Fin D → ℝ, 1 ≤ ∑ a, h a ^ 2 → ∑ a, h a ^ 2 ≤ (D:ℝ)*(q:ℝ)^2 →
      ∃ b s, ∃ J : Finset (Fin m), m ≤ 32*J.card ∧ ∀ j ∈ J,
        (δ*n ≤ ∑ i, (V b h j i / W s)^2) ∧ ((∑ i, (V b h j i / W s)^2) ≤ C))
    (hlab : ∀ b, Nonempty (LocalLabels (scaledBox q (V b) W)
      √((1-δ)*n) √((1-δ/2)*n) √(n:ℝ) (√(n:ℝ)+3*√C) L F B ℓ)) :
    ∃ g : (Fin D → Fin q) → Palette S T m n L F (2*B) ℓ (binCount k q D),
      AvoidsNested g := by
  let lab := fun b => Classical.choice (hlab b)
  let η : ℝ := δ*(1/(D:ℝ))/48
  let g : (Fin D → Fin q) → Palette S T m n L F (2*B) ℓ (binCount k q D) :=
    fun x b =>
      (fun s => (lab b).coarse s x,
       fun p => ((lab b).list x p,
         fun i => fineBin k q D η (V b (boxPoint x) ((lab b).list x p) i)))
  have hpos : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hη : (1/10000:ℝ) * (1/(k:ℝ)^2) * (1/(D:ℝ))/48 ≤ η :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hδ (by positivity)) (by norm_num)
  have bound (b) (x : Fin D → Fin q) j i : |V b (boxPoint x) j i| ≤ q*√(D:ℝ) := by
    refine hV _ _ _ _ fun a => ?_
    unfold boxPoint
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact (Nat.cast_le.mpr (x a).isLt.le)
  refine ⟨g, ?_⟩
  intro x y z w h hlo hhi hx hy hz ex ey
  obtain ⟨b,s,J,hJ,hmoderate⟩ := hmix h hlo hhi
  have ax : boxPoint y = boxPoint x + h := funext hx
  have ay : boxPoint z = boxPoint y + h := funext hy
  have az : boxPoint w = boxPoint z + h := funext hz
  have tr₁ (j i) : V b (boxPoint y) j i = V b (boxPoint x) j i + V b h j i := by
    rw [ax, map_add]; rfl
  have tr₂ (j i) : V b (boxPoint z) j i = V b (boxPoint y) j i + V b h j i := by
    rw [ay, map_add]; rfl
  have tr₃ (j i) : V b (boxPoint w) j i = V b (boxPoint x) j i + 3*V b h j i := by
    rw [az,map_add, Pi.add_apply, Pi.add_apply,tr₂,tr₁]
    ring
  have scaled₁ (j i) : V b (boxPoint y) j i / W s =
      V b (boxPoint x) j i / W s + V b h j i / W s := by rw [tr₁, add_div]
  have scaled₃ (j i) : V b (boxPoint w) j i / W s =
      V b (boxPoint x) j i / W s + 3*(V b h j i / W s) := by rw [tr₃]; ring
  have sameCode : (lab b).coarse s x = (lab b).coarse s w :=
    congrFun (congrArg Prod.fst (congrFun ex b)) s
  let t := ((lab b).coarse s x).1
  have severe : m ≤ 32 * #{j | ∃ v ∈ (lab b).centres s t j,
        dist (scaledBox q (V b) W s y j) v ≤ √((1-δ)*n)} := by
    refine hJ.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro j hj
    obtain ⟨hl,hu⟩ := hmoderate j hj
    have d : dist (scaledBox q (V b) W s x j) (scaledBox q (V b) W s w j) ≤ 3*√C :=
      outer_gap (fun i => V b (boxPoint x) j i / W s) (fun i => V b (boxPoint w) j i / W s)
        (fun i => V b h j i / W s) (scaled₃ j) hu
    obtain ⟨v,hv,hxv,hwv⟩ := (lab b).same s x w j sameCode
      (show dist _ _ + √(n:ℝ) ≤ √(n:ℝ)+3*√C by linarith)
    refine mem_filter.mpr ⟨mem_univ _,v,hv,?_⟩
    exact inner_distance (fun i => V b (boxPoint x) j i / W s)
      (fun i => V b (boxPoint y) j i / W s) (fun i => V b (boxPoint w) j i / W s)
      (fun i => v i) (fun i => V b h j i / W s) (scaled₁ j) (scaled₃ j)
      hxv hwv hpos.le hle hl
  obtain ⟨p,v,hv,hv'⟩ := (lab b).hit s y t severe
  let j := (lab b).list y p
  have listEq : j = (lab b).list z p :=
    congrArg (fun u => (u.2 p).1) (congrFun ey b)
  have bins (i) : ⌊V b (boxPoint y) j i / η⌋ = ⌊V b (boxPoint z) j i / η⌋ := by
    have hbin : fineBin k q D η (V b (boxPoint y) j i) =
        fineBin k q D η (V b (boxPoint z) ((lab b).list z p) i) :=
      congrArg (fun u => (u.2 p).2 i) (congrFun ey b)
    rw [← listEq] at hbin
    exact fineBin_identifies hk hD hη (bound b y j i) (bound b z j i) hbin
  have hprox : dist (scaledBox q (V b) W s x j) (scaledBox q (V b) W s y j) ≤
      δ/48*√(n:ℝ) :=
    fine_proximity (V b (boxPoint x) j) (V b (boxPoint y) j) (V b (boxPoint z) j)
      hpos (by positivity) (hW s) (fun i => by rw [tr₂,tr₁]; ring) rfl bins
  exact ((lab b).good s x j v hv).not_ge
    (near_shell_impossible hpos hle hn _ _ _ hprox hv').le

end
end E160Upper

#print axioms E160Upper.nested_palette
