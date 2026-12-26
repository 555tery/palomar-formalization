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


theorem lineIntDiff_zero_constant (f : ZMod n → ℤ) (hf : lineIntDiff n f = 0)
    (x : ZMod n) : f x = f 0 := by
  have hstep (x : ZMod n) : f (x+1)=f x := by
    have h := congrFun hf x
    change f (x+1)-f x=0 at h
    exact sub_eq_zero.mp h
  have hnat (i : ℕ) : f (i : ZMod n)=f 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := hstep (i : ZMod n)
      simpa [Nat.cast_succ] using h.trans ih
  simpa only [ZMod.natCast_zmod_val] using hnat x.val

def gridRowTotal (f : (ZMod n × ZMod n) → ℤ) (x : ZMod n) : ℤ :=
  ∑ y : ZMod n, f (x,y)

theorem gridCycle_row_shift
    (f : ((ZMod n × ZMod n) → ℤ) × ((ZMod n × ZMod n) → ℤ))
    (hf : f ∈ (gridIntBoundary n).ker) (x : ZMod n) :
    gridRowTotal n f.1 (x+1) = gridRowTotal n f.1 x := by
  classical
  have h (y : ZMod n) :
      (f.1 (x+1,y)-f.1 (x,y)) + (f.2 (x,y+1)-f.2 (x,y))=0 := by
    have hz := congrFun (show gridIntBoundary n f = 0 from hf) (x,y)
    simpa [gridIntBoundary,gridIntShiftDiff] using hz
  have hs : (∑ y : ZMod n, ((f.1 (x+1,y)-f.1 (x,y)) +
      (f.2 (x,y+1)-f.2 (x,y)))) = 0 :=
    Finset.sum_eq_zero (fun y _ => h y)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib] at hs
  have hv : (∑ y : ZMod n, f.2 (x,y+1)) = ∑ y : ZMod n, f.2 (x,y) :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
  rw [hv,sub_self,add_zero,sub_eq_zero] at hs
  exact hs

/-- Integral torus cycle decomposition into square boundaries and axis loops. -/
theorem grid_cycle_curl_axes
    (f : ((ZMod n × ZMod n) → ℤ) × ((ZMod n × ZMod n) → ℤ))
    (hf : f ∈ (gridIntBoundary n).ker) :
    ∃ (h : (ZMod n × ZMod n) → ℤ) (a : ℤ) (b : ZMod n → ℤ),
      f = gridCurl n h + a • gridXAxis n (intPointDelta 0) + gridYAxis n b := by
  classical
  let a := gridRowTotal n f.1 0
  have hd : lineIntDiff n (gridRowTotal n f.1)=0 := by
    funext x
    change gridRowTotal n f.1 (x+1)-gridRowTotal n f.1 x=0
    exact sub_eq_zero.mpr (gridCycle_row_shift n f hf x)
  have hrow (x : ZMod n) :
      ∃ g, lineIntDiff n g = fun y => f.1 (x,y)-a*intPointDelta 0 y := by
    have ht : (fun y => f.1 (x,y)-a*intPointDelta 0 y) ∈ (lineIntTotal n).ker := by
      change (∑ y : ZMod n, (f.1 (x,y)-a*intPointDelta 0 y))=0
      rw [Finset.sum_sub_distrib,← Finset.mul_sum]
      have hs : (∑ y : ZMod n, intPointDelta (0 : ZMod n) y)=1 := lineIntTotal_delta n 0
      rw [hs,mul_one]
      exact sub_eq_zero.mpr (lineIntDiff_zero_constant n _ hd x)
    rw [← lineIntDiff_range n] at ht
    exact ht
  choose G hG using hrow
  let h : (ZMod n × ZMod n) → ℤ := fun z => G z.1 z.2
  have hu (x y : ZMod n) :
      f.1 (x,y) = (h (x,y+1)-h (x,y)) + a*intPointDelta 0 y := by
    have hh := congrFun (hG x) y
    change h (x,y+1)-h (x,y) = f.1 (x,y)-a*intPointDelta 0 y at hh
    omega
  let R (x y : ZMod n) := f.2 (x,y)+h (x+1,y)-h (x,y)
  have hRstep (x y : ZMod n) : R x (y+1) = R x y := by
    have hc : (f.1 (x+1,y)-f.1 (x,y)) + (f.2 (x,y+1)-f.2 (x,y))=0 := by
      have hh := congrFun (show gridIntBoundary n f = 0 from hf) (x,y)
      simpa [gridIntBoundary,gridIntShiftDiff] using hh
    have h1 := hu (x+1) y
    have h0 := hu x y
    dsimp [R]
    omega
  have hR (x y : ZMod n) : R x y = R x 0 := by
    apply lineIntDiff_zero_constant n (R x)
    funext z
    change R x (z+1)-R x z=0
    exact sub_eq_zero.mpr (hRstep x z)
  refine ⟨h,a,fun x => R x 0,?_⟩
  apply Prod.ext
  · funext z
    obtain ⟨x,y⟩ := z
    simpa [gridCurl,gridXAxis,gridYAxis,gridIntShiftDiff,zsmul_eq_mul] using hu x y
  · funext z
    obtain ⟨x,y⟩ := z
    have hh := hR x y
    dsimp [R] at hh
    simp [gridCurl,gridXAxis,gridYAxis,gridIntShiftDiff,zsmul_eq_mul,R]
    omega

#print axioms grid_cycle_curl_axes

#print axioms lineIntDiff_range

end BurnsideRankTwo
