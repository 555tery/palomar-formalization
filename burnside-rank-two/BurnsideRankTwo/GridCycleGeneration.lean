module

public import BurnsideRankTwo.PeriodicLiftNorm

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable (n : ℕ) [NeZero n]

def lineIntTotal : (ZMod n → ℤ) →+ ℤ where
  toFun f := ∑ x, f x
  map_zero' := by simp
  map_add' f g := by simp [Finset.sum_add_distrib]

def lineIntDiff : (ZMod n → ℤ) →+ (ZMod n → ℤ) where
  toFun f x := f (x+1)-f x
  map_zero' := by funext x; simp
  map_add' f g := by funext x; simp; abel

theorem lineIntTotal_delta (a : ZMod n) :
    lineIntTotal n (intPointDelta a) = 1 := by
  classical
  change (∑ x : ZMod n, intPointDelta a x) = 1
  rw [Finset.sum_eq_single a]
  · simp [intPointDelta]
  · intro b _ hb; simp [intPointDelta,hb]
  · simp

theorem lineIntTotal_diff (f : ZMod n → ℤ) :
    lineIntTotal n (lineIntDiff n f) = 0 := by
  change (∑ x : ZMod n, (f (x+1)-f x)) = 0
  rw [Finset.sum_sub_distrib,sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)

theorem lineDelta_diff (a : ZMod n) :
    lineIntDiff n (intPointDelta a) = intPointDelta (a-1)-intPointDelta a := by
  funext x
  have he : x+1=a ↔ x=a-1 := eq_sub_iff_add_eq.symm
  simp [lineIntDiff,intPointDelta,he]

theorem lineDelta_mem_range (i : ℕ) :
    intPointDelta (i : ZMod n)-intPointDelta 0 ∈ (lineIntDiff n).range := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hgen : -(lineIntDiff n (intPointDelta (((i+1 : ℕ) : ZMod n)))) ∈
        (lineIntDiff n).range := by
      apply (lineIntDiff n).range.neg_mem
      exact ⟨intPointDelta (((i+1 : ℕ) : ZMod n)),rfl⟩
    rw [lineDelta_diff] at hgen
    have he : (((i+1 : ℕ) : ZMod n)-1) = (i : ZMod n) := by simp
    rw [he] at hgen
    have hh := (lineIntDiff n).range.add_mem hgen ih
    convert hh using 1 <;> abel

/-- Integral exactness on the cyclic line. -/
theorem lineIntDiff_range : (lineIntDiff n).range = (lineIntTotal n).ker := by
  apply le_antisymm
  · rintro _ ⟨f,rfl⟩
    exact lineIntTotal_diff n f
  · intro f hf
    classical
    have he : f = ∑ a : ZMod n, f a • (intPointDelta a-intPointDelta 0) := by
      funext v
      simp only [Finset.sum_apply,zsmul_eq_mul,Pi.mul_apply,Pi.intCast_apply,Int.cast_id,Pi.sub_apply,mul_sub]
      rw [Finset.sum_sub_distrib,← Finset.sum_mul]
      have hz : ∑ a : ZMod n, f a = 0 := hf
      rw [hz,zero_mul,sub_zero,Finset.sum_eq_single v]
      · simp [intPointDelta]
      · intro a _ ha; simp [intPointDelta,Ne.symm ha]
      · simp
    rw [he]
    apply AddSubgroup.sum_mem
    intro a _
    have ha := lineDelta_mem_range n a.val
    rw [ZMod.natCast_zmod_val] at ha
    exact (lineIntDiff n).range.zsmul_mem ha (f a)

#print axioms lineIntDiff_range

end BurnsideRankTwo
