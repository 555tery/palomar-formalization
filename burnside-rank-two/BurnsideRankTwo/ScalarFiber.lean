module

public import Mathlib

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable (B : Type*) (d : ℕ)

def fiberExtend (f : B × Fin d → ℤ) (last : B → ℤ) :
    B × Fin (d+1) → ℤ :=
  fun x => Fin.lastCases (last x.1) (fun i => f (x.1,i)) x.2

@[simp] theorem fiberExtend_castSucc (f : B × Fin d → ℤ) (last : B → ℤ) (b : B) (i : Fin d) :
    fiberExtend B d f last (b,i.castSucc) = f (b,i) := by
  simp [fiberExtend]

@[simp] theorem fiberExtend_last (f : B × Fin d → ℤ) (last : B → ℤ) (b : B) :
    fiberExtend B d f last (b,Fin.last d) = last b := by
  simp [fiberExtend]

def fiberDiff : (B × Fin (d+1) → ℤ) →+ (B × Fin d → ℤ) where
  toFun f x := f (x.1,x.2.castSucc) - f (x.1,Fin.last d)
  map_zero' := by ext; simp
  map_add' f g := by
    funext x
    change f _ + g _ - (f _ + g _) = (f _ - f _) + (g _ - g _)
    ring

theorem fiberDiff_surjective : Function.Surjective (fiberDiff B d) := by
  intro f
  refine ⟨fiberExtend B d f 0, ?_⟩
  ext x
  simp [fiberDiff]

theorem fiberDiff_ker :
    (fiberDiff B d).ker =
      AddSubgroup.closure (Set.range (fun g : B → ℤ => fun x : B × Fin (d+1) => g x.1)) := by
  apply le_antisymm
  · intro f hf
    apply AddSubgroup.subset_closure
    refine ⟨fun b => f (b,Fin.last d), ?_⟩
    funext x
    rcases x with ⟨b,i⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rfl
    · have h := congrFun hf (b,j)
      change f (b,j.castSucc) - f (b,Fin.last d) = 0 at h
      exact (sub_eq_zero.mp h).symm
  · rw [AddSubgroup.closure_le]
    rintro f ⟨g,rfl⟩
    ext x
    simp [fiberDiff]

def fiberSum : (B × Fin (d+1) → ℤ) →+ (B → ℤ) where
  toFun f b := ∑ i : Fin (d+1), f (b,i)
  map_zero' := by ext; simp
  map_add' f g := by
    ext b
    simp [Finset.sum_add_distrib]

abbrev fiberZeroSum := (fiberSum B d).ker

def fiberDualLift (g : B × Fin d → ℤ) : B × Fin (d+1) → ℤ :=
  fiberExtend B d g (fun b => -∑ i : Fin d, g (b,i))

theorem dualLift_mem_zeroSum (g : B × Fin d → ℤ) :
    fiberDualLift B d g ∈ fiberZeroSum B d := by
  change fiberSum B d (fiberDualLift B d g) = 0
  funext b
  simp [fiberSum, fiberDualLift, Fin.sum_univ_castSucc]

theorem fiberZeroSum_basis (f : B × Fin (d+1) → ℤ) (hf : f ∈ fiberZeroSum B d) :
    fiberDualLift B d (fun x => f (x.1,x.2.castSucc)) = f := by
  funext x
  rcases x with ⟨b,i⟩
  have he := congrFun hf b
  change (∑ j : Fin (d+1), f (b,j)) = 0 at he
  rw [Fin.sum_univ_castSucc] at he
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [fiberDualLift]
    linarith
  · simp [fiberDualLift]

theorem dualPairing [Fintype B] (f : B × Fin (d+1) → ℤ) (g : B × Fin d → ℤ) :
    (∑ x : B × Fin (d+1), f x * fiberDualLift B d g x) =
      ∑ x : B × Fin d, fiberDiff B d f x * g x := by
  classical
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fin.sum_univ_castSucc]
  simp [fiberDualLift, fiberDiff, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

def modFiberSum : (B × Fin d → ℤ) →+ (B → ZMod (d+1)) where
  toFun f b := ∑ i : Fin d, (f (b,i) : ZMod (d+1))
  map_zero' := by ext; simp
  map_add' f g := by
    ext b
    simp [Finset.sum_add_distrib]

theorem modFiberSum_surjective (hd : 0 < d) :
    Function.Surjective (modFiberSum B d) := by
  classical
  intro f
  let a : B → ℤ := fun b => Classical.choose (ZMod.intCast_surjective (f b))
  have ha (b : B) : (a b : ZMod (d+1)) = f b :=
    Classical.choose_spec (ZMod.intCast_surjective (f b))
  refine ⟨fun x => if x.2 = ⟨0,hd⟩ then a x.1 else 0, ?_⟩
  funext b
  simp [modFiberSum, ha]

theorem fiberZeroSum_image :
    (fiberZeroSum B d).map (fiberDiff B d) = (modFiberSum B d).ker := by
  classical
  ext f
  constructor
  · rintro ⟨g,hg,rfl⟩
    change modFiberSum B d (fiberDiff B d g) = 0
    funext b
    have hh := congrFun hg b
    change (∑ i : Fin (d+1), g (b,i)) = 0 at hh
    rw [Fin.sum_univ_castSucc] at hh
    have he : ∑ i : Fin d, (g (b,i.castSucc) - g (b,Fin.last d)) =
        -(d+1 : ℤ) * g (b,Fin.last d) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      linarith
    change (∑ i : Fin d, ((g (b,i.castSucc) - g (b,Fin.last d) : ℤ) : ZMod (d+1))) = 0
    rw [← Int.cast_sum, he]
    have hz : ((d+1 : ℤ) : ZMod (d+1)) = 0 := by
      change (((d+1 : ℕ) : ℤ) : ZMod (d+1)) = 0
      simp
    rw [Int.cast_mul, Int.cast_neg, hz, neg_zero, zero_mul]
  · intro hf
    have hdiv (b : B) : (d+1 : ℤ) ∣ ∑ i : Fin d, f (b,i) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      have hh := congrFun hf b
      change (∑ i : Fin d, (f (b,i) : ZMod (d+1))) = 0 at hh
      simpa only [Int.cast_sum] using hh
    let a : B → ℤ := fun b => Classical.choose (hdiv b)
    have ha (b : B) : (∑ i : Fin d, f (b,i)) = (d+1 : ℤ) * a b :=
      Classical.choose_spec (hdiv b)
    let g : B × Fin (d+1) → ℤ := fiberExtend B d (fun x => f x - a x.1) (-a)
    refine ⟨g, ?_, ?_⟩
    · change fiberSum B d g = 0
      funext b
      change (∑ i : Fin (d+1), g (b,i)) = 0
      rw [Fin.sum_univ_castSucc]
      simp [g, Finset.sum_sub_distrib, nsmul_eq_mul]
      linarith [ha b]
    · ext x
      simp [fiberDiff, g]

theorem fiberZeroSum_index [Fintype B] (hd : 0 < d) :
    ((fiberZeroSum B d).map (fiberDiff B d)).index = (d+1)^Fintype.card B := by
  rw [fiberZeroSum_image, AddSubgroup.index_ker,
    (modFiberSum B d).range_eq_top_of_surjective (modFiberSum_surjective B d hd),
    AddSubgroup.card_top, Nat.card_pi]
  simp [Nat.card_zmod]

end BurnsideRankTwo
