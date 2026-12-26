module

public import BurnsideRankTwo.GraphContractionPaths
public import BurnsideRankTwo.Pessolano.Torus
public import Mathlib

@[expose] public section

namespace BurnsideRankTwo
namespace GridContraction
open OMA.S_mo_485088

def coarseCoord (p l : ℕ) (x : ZMod (p*l)) : ZMod l :=
  (x.val / p : ℕ)

def residueVal (p l : ℕ) (x : ZMod (p*l)) : ℕ := x.val % p

theorem coarseCoord_natCast (p l a : ℕ) (hp : 0 < p) :
    coarseCoord p l (a : ZMod (p*l)) = (a/p : ℕ) := by
  rw [coarseCoord, ZMod.val_natCast]
  have h : a%(p*l)+p*(l*(a/(p*l))) = a := by
    rw [← Nat.mul_assoc, Nat.mod_add_div]
  have hd := congrArg (fun n : ℕ => n/p) h
  rw [Nat.add_mul_div_left _ _ hp] at hd
  have he := congrArg (fun n : ℕ => (n : ZMod l)) hd
  simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] using he

theorem residue_natCast (p l a : ℕ) :
    residueVal p l (a : ZMod (p*l)) = a%p := by
  rw [residueVal, ZMod.val_natCast, Nat.mod_mod_of_dvd a (dvd_mul_right p l)]

theorem coarseCoord_shift (p l : ℕ) (hp : 0 < p) [NeZero (p*l)]
    (a : ℕ) (x : ZMod (p*l)) :
    coarseCoord p l ((p*a : ℕ)+x) = (a : ZMod l)+coarseCoord p l x := by
  obtain ⟨b,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [← Nat.cast_add, coarseCoord_natCast _ _ _ hp, coarseCoord_natCast _ _ _ hp,
    Nat.add_comm (p*a) b, Nat.add_mul_div_left _ _ hp, Nat.cast_add, add_comm]

theorem residue_shift (p l : ℕ) [NeZero (p*l)]
    (a : ℕ) (x : ZMod (p*l)) :
    residueVal p l ((p*a : ℕ)+x) = residueVal p l x := by
  obtain ⟨b,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [← Nat.cast_add, residue_natCast, residue_natCast, Nat.add_mod]
  simp

/-- A positive fine edge increments the coarse coordinate exactly when
its starting residue is the last one in the block. -/
theorem coarseCoord_succ (p l : ℕ) (hp : 1 < p) [NeZero (p*l)]
    (x : ZMod (p*l)) :
    coarseCoord p l (x+1) = coarseCoord p l x +
      if residueVal p l x+1=p then 1 else 0 := by
  obtain ⟨a,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [← Nat.cast_one, ← Nat.cast_add, coarseCoord_natCast _ _ _ (by omega),
    coarseCoord_natCast _ _ _ (by omega), residue_natCast,
    Nat.add_div (by omega : 0<p), Nat.div_eq_of_lt hp, Nat.mod_eq_of_lt hp, add_zero]
  have hm := Nat.mod_lt a (by omega : 0<p)
  by_cases he : a%p+1=p
  · have hh : p ≤ a%p+1 := by omega
    simp [he,hh]
  · have hh : ¬ p ≤ a%p+1 := by omega
    simp [he,hh]

/-- Every fine coordinate has unique coarse coordinate and residue.
This is the integral block decomposition underlying graph contraction. -/
def coordinateEquiv (p l : ℕ) (hp : 0<p)
    [NeZero l] [NeZero (p*l)] : ZMod (p*l) ≃ ZMod l × Fin p where
  toFun x := (coarseCoord p l x, ⟨residueVal p l x, Nat.mod_lt _ hp⟩)
  invFun x := ((p*x.1.val+x.2.val : ℕ) : ZMod (p*l))
  left_inv x := by
    have hq : x.val / p < l := by
      apply (Nat.div_lt_iff_lt_mul hp).2
      simpa [Nat.mul_comm] using ZMod.val_lt x
    change ((p*(coarseCoord p l x).val+residueVal p l x : ℕ) : ZMod (p*l)) = x
    rw [coarseCoord, ZMod.val_natCast_of_lt hq, residueVal, Nat.div_add_mod, ZMod.natCast_zmod_val]
  right_inv x := by
    rcases x with ⟨q,r⟩
    apply Prod.ext
    · change coarseCoord p l ((p*q.val+r.val : ℕ) : ZMod (p*l)) = q
      rw [coarseCoord_natCast p l _ hp, Nat.add_comm (p*q.val) r.val,
        Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt r.isLt, zero_add, ZMod.natCast_zmod_val]
    · apply Fin.ext
      change residueVal p l ((p*q.val+r.val : ℕ) : ZMod (p*l)) = r.val
      rw [residue_natCast, Nat.add_mod]
      simp [Nat.mod_eq_of_lt r.isLt]

abbrev Grid (n : ℕ) := Multiplicative (ZMod n × ZMod n)

def gridProjection (n : ℕ) : Words 2 →* Grid n :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (if i=0 then ((1,0) : ZMod n × ZMod n) else (0,1))

@[simp] theorem gridProjection_x (n : ℕ) :
    gridProjection n (FreeGroup.of (0 : Fin 2)) = Multiplicative.ofAdd (1,0) := by
  rw [gridProjection, FreeGroup.lift_apply_of, if_pos rfl]

@[simp] theorem gridProjection_y (n : ℕ) :
    gridProjection n (FreeGroup.of (1 : Fin 2)) = Multiplicative.ofAdd (0,1) := by
  rw [gridProjection, FreeGroup.lift_apply_of, if_neg (by decide : (1 : Fin 2) ≠ 0)]

def coarseVertex (p l : ℕ) (a : Grid (p*l)) : Grid l :=
  Multiplicative.ofAdd (coarseCoord p l a.toAdd.1,coarseCoord p l a.toAdd.2)

def edgeLabel (p l : ℕ) (a : Grid (p*l)) (i : Fin 2) : Words 2 :=
  if residueVal p l (if i=0 then a.toAdd.1 else a.toAdd.2)+1=p
  then FreeGroup.of i else 1

/-- The state-dependent contraction labels satisfy the exact endpoint
condition used by the generic path contraction theorem. -/
theorem edgeLabel_endpoint (p l : ℕ) (hp : 1<p) [NeZero (p*l)]
    (a : Grid (p*l)) (i : Fin 2) :
    coarseVertex p l (a*gridProjection (p*l) (FreeGroup.of i)) =
      coarseVertex p l a*gridProjection l (edgeLabel p l a i) := by
  have hi : i=0 ∨ i=1 := by
    by_cases h : i=0
    · exact Or.inl h
    · right
      have hv : i.val ≠ 0 := fun hv => h (Fin.ext hv)
      apply Fin.ext
      omega
  rcases hi with rfl|rfl
  · rw [gridProjection_x]
    simp only [edgeLabel, if_pos rfl, ite_true]
    have he := coarseCoord_succ p l hp a.toAdd.1
    by_cases h : residueVal p l a.toAdd.1+1=p
    · rw [if_pos h, gridProjection_x]
      simp only [if_pos h] at he
      change Multiplicative.ofAdd (coarseCoord p l (a.toAdd.1+1),coarseCoord p l (a.toAdd.2+0)) =
        Multiplicative.ofAdd (coarseCoord p l a.toAdd.1+1,coarseCoord p l a.toAdd.2+0)
      rw [he]
      simp
    · rw [if_neg h,map_one,mul_one]
      simp only [if_neg h,add_zero] at he
      change Multiplicative.ofAdd (coarseCoord p l (a.toAdd.1+1),coarseCoord p l (a.toAdd.2+0)) =
        Multiplicative.ofAdd (coarseCoord p l a.toAdd.1,coarseCoord p l a.toAdd.2)
      rw [he,add_zero]
  · rw [gridProjection_y]
    simp only [edgeLabel, if_neg (by decide : (1 : Fin 2) ≠ 0)]
    have he := coarseCoord_succ p l hp a.toAdd.2
    by_cases h : residueVal p l a.toAdd.2+1=p
    · rw [if_pos h, gridProjection_y]
      simp only [if_pos h] at he
      change Multiplicative.ofAdd (coarseCoord p l (a.toAdd.1+0),coarseCoord p l (a.toAdd.2+1)) =
        Multiplicative.ofAdd (coarseCoord p l a.toAdd.1+0,coarseCoord p l a.toAdd.2+1)
      rw [he]
      simp
    · rw [if_neg h,map_one,mul_one]
      simp only [if_neg h,add_zero] at he
      change Multiplicative.ofAdd (coarseCoord p l (a.toAdd.1+0),coarseCoord p l (a.toAdd.2+1)) =
        Multiplicative.ofAdd (coarseCoord p l a.toAdd.1,coarseCoord p l a.toAdd.2)
      rw [he,add_zero]

theorem edgeLabel_block_shift (p l : ℕ) [NeZero (p*l)] (r s : ℕ)
    (a : Grid (p*l)) (i : Fin 2) :
    edgeLabel p l (Multiplicative.ofAdd (((p*r : ℕ) : ZMod (p*l)),((p*s : ℕ) : ZMod (p*l)))*a) i =
      edgeLabel p l a i := by
  have hi : i=0 ∨ i=1 := by
    by_cases h : i=0
    · exact Or.inl h
    · right
      have hv : i.val ≠ 0 := fun hv => h (Fin.ext hv)
      apply Fin.ext
      omega
  rcases hi with rfl|rfl
  · simp only [edgeLabel, if_pos rfl, ite_true]
    change (if residueVal p l ((p*r : ℕ)+a.toAdd.1)+1=p then _ else _) = _
    rw [residue_shift]
  · simp only [edgeLabel, if_neg (by decide : (1 : Fin 2) ≠ 0)]
    change (if residueVal p l ((p*s : ℕ)+a.toAdd.2)+1=p then _ else _) = _
    rw [residue_shift]

end GridContraction
end BurnsideRankTwo
