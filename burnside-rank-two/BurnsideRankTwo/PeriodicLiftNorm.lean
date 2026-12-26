module

public import BurnsideRankTwo.CoefficientArrayNorm
public import BurnsideRankTwo.GridArrayBoundary
public import BurnsideRankTwo.AxisCycles
public import BurnsideRankTwo.GridConstantArray
public import BurnsideRankTwo.EdgeArrayShift
public import BurnsideRankTwo.PrimePowerReduction

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators
open OMA.S_mo_485088

/-- Pullback commutes with translation sums along an actual additive map.
This is an equality of coefficient arrays, not an assertion about cycles. -/
theorem periodic_pullback_norm_sum
    {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (π : A →+ B) (f : B → ℤ) (t g x : A) (n : ℕ) :
    (∑ j ∈ Finset.range n, f (π (x + t + j • g))) =
      ∑ j ∈ Finset.range n, f (π x + π t + j • π g) := by
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_add, map_nsmul]

/-- A norm taken over several complete periods is the corresponding integer
multiple of a single-period norm. -/
theorem norm_sum_multiple_of_order
    {A : Type*} [AddCommGroup A]
    (f : A → ℤ) (x g : A) (d q : ℕ) (hd : d • g = 0) :
    (∑ j ∈ Finset.range (d*q), f (x + j • g)) =
      q • (∑ j ∈ Finset.range d, f (x + j • g)) := by
  apply sum_range_periodic_mul
  intro j
  rw [add_nsmul, hd, zero_add]

/-- Coordinatewise pullback of the two signed edge arrays. -/
def gridEdgePullback {A B : Type*} (π : A → B) :
    ((B → ℤ) × (B → ℤ)) →+ ((A → ℤ) × (A → ℤ)) where
  toFun f := (fun x => f.1 (π x), fun x => f.2 (π x))
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A grid cover whose coordinate shifts descend to the corresponding shifts
commutes with the signed edge boundary. -/
theorem grid_boundary_pullback
    (n m : ℕ) [NeZero n] [NeZero m]
    (π : (ZMod n × ZMod n) →+ (ZMod m × ZMod m))
    (hx : π (1,0) = (1,0)) (hy : π (0,1) = (0,1))
    (f : ((ZMod m × ZMod m) → ℤ) × ((ZMod m × ZMod m) → ℤ)) :
    gridIntBoundary n (gridEdgePullback π f) =
      fun x => gridIntBoundary m f (π x) := by
  funext x
  simp [gridIntBoundary, gridIntShiftDiff, gridEdgePullback, map_add, hx, hy]

/-- A pulled-back lower cycle is an upper cycle. This does not by itself
assert that the upper cycle is a Burnside relation. -/
theorem grid_cycle_pullback
    (n m : ℕ) [NeZero n] [NeZero m]
    (π : (ZMod n × ZMod n) →+ (ZMod m × ZMod m))
    (hx : π (1,0) = (1,0)) (hy : π (0,1) = (0,1))
    (f : ((ZMod m × ZMod m) → ℤ) × ((ZMod m × ZMod m) → ℤ))
    (hf : f ∈ (gridIntBoundary m).ker) :
    gridEdgePullback π f ∈ (gridIntBoundary n).ker := by
  change gridIntBoundary n (gridEdgePullback π f) = 0
  rw [grid_boundary_pullback n m π hx hy]
  have h : gridIntBoundary m f = 0 := hf
  rw [h]
  rfl

/-- Pull back an integer array along a map of vertex sets. -/
def gridScalarPullback {A B : Type*} (π : A → B) : (B → ℤ) →+ (A → ℤ) where
  toFun f x := f (π x)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem grid_delta_pullback
    {A B : Type} [Fintype A] [DecidableEq B] (π : A → B) (a : B) :
    gridScalarPullback π (intPointDelta a) =
      ∑ b : A, if π b = a then intPointDelta b else 0 := by
  classical
  funext x
  rw [Finset.sum_apply, Finset.sum_eq_single x]
  · by_cases h : π x = a <;> simp [gridScalarPullback, intPointDelta, h]
  · intro b _ hb
    by_cases h : π b = a <;> simp [h, intPointDelta, Ne.symm hb]
  · simp

/-- Boundary of an elementary oriented face, in the signed array convention. -/
def gridCurl (n : ℕ) [NeZero n] :
    ((ZMod n × ZMod n) → ℤ) →+
      (((ZMod n × ZMod n) → ℤ) × ((ZMod n × ZMod n) → ℤ)) where
  toFun f := (gridIntShiftDiff n (0,1) f, -gridIntShiftDiff n (1,0) f)
  map_zero' := by simp
  map_add' f g := by simp [add_comm]

theorem gridCurl_pullback
    (n m : ℕ) [NeZero n] [NeZero m]
    (π : (ZMod n × ZMod n) →+ (ZMod m × ZMod m))
    (hx : π (1,0) = (1,0)) (hy : π (0,1) = (0,1))
    (f : (ZMod m × ZMod m) → ℤ) :
    gridEdgePullback π (gridCurl m f) =
      gridCurl n (gridScalarPullback π f) := by
  apply Prod.ext <;> funext x <;>
    simp [gridEdgePullback, gridScalarPullback, gridCurl, gridIntShiftDiff, map_add, hx, hy]

/-- The pullback of a lower elementary square is the sum of the upper
elementary squares over the fibre of its basepoint. -/
theorem grid_square_pullback
    (n m : ℕ) [NeZero n] [NeZero m]
    (π : (ZMod n × ZMod n) →+ (ZMod m × ZMod m))
    (hx : π (1,0) = (1,0)) (hy : π (0,1) = (0,1))
    (a : ZMod m × ZMod m) :
    gridEdgePullback π (gridCurl m (intPointDelta a)) =
      ∑ b : ZMod n × ZMod n, if π b = a then gridCurl n (intPointDelta b) else 0 := by
  classical
  rw [gridCurl_pullback n m π hx hy, grid_delta_pullback, map_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : π b = a <;> simp [h]

/-- An x-axis loop has constant x coefficient on one horizontal row. -/
def gridXAxis (n : ℕ) : (ZMod n → ℤ) →+
    (((ZMod n × ZMod n) → ℤ) × ((ZMod n × ZMod n) → ℤ)) where
  toFun f := (fun v => f v.2, 0)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A y-axis loop has constant y coefficient on one vertical column. -/
def gridYAxis (n : ℕ) : (ZMod n → ℤ) →+
    (((ZMod n × ZMod n) → ℤ) × ((ZMod n × ZMod n) → ℤ)) where
  toFun f := (0, fun v => f v.1)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem grid_xaxis_pullback (n m : ℕ) [NeZero n] (ρ : ZMod n → ZMod m) (a : ZMod m) :
    gridEdgePullback (fun v => (ρ v.1, ρ v.2)) (gridXAxis m (intPointDelta a)) =
      ∑ b : ZMod n, if ρ b = a then gridXAxis n (intPointDelta b) else 0 := by
  classical
  have h (f : ZMod m → ℤ) :
      gridEdgePullback (fun v => (ρ v.1, ρ v.2)) (gridXAxis m f) =
        gridXAxis n (gridScalarPullback ρ f) := rfl
  rw [h, grid_delta_pullback, map_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : ρ b = a <;> simp [hb]

theorem grid_yaxis_pullback (n m : ℕ) [NeZero n] (ρ : ZMod n → ZMod m) (a : ZMod m) :
    gridEdgePullback (fun v => (ρ v.1, ρ v.2)) (gridYAxis m (intPointDelta a)) =
      ∑ b : ZMod n, if ρ b = a then gridYAxis n (intPointDelta b) else 0 := by
  classical
  have h (f : ZMod m → ℤ) :
      gridEdgePullback (fun v => (ρ v.1, ρ v.2)) (gridYAxis m f) =
        gridYAxis n (gridScalarPullback ρ f) := rfl
  rw [h, grid_delta_pullback, map_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : ρ b = a <;> simp [hb]

#print axioms grid_xaxis_pullback
#print axioms grid_yaxis_pullback


theorem grid_row_delta_sum (n s : ℕ) [NeZero n] (v : ZMod n × ZMod n) :
    (∑ r ∈ Finset.range n, intPointDelta (-(r : ZMod n),-(s : ZMod n)) v) =
      intPointDelta (-(s : ZMod n)) v.2 := by
  classical
  rw [Finset.sum_eq_single (-v.1).val]
  · simp [intPointDelta,Prod.ext_iff]
  · intro r hr hne
    unfold intPointDelta
    apply if_neg
    intro he
    have hh := congrArg Prod.fst he
    have hr' : r<n := Finset.mem_range.mp hr
    have hc : (r : ZMod n) = -v.1 := by simpa using congrArg Neg.neg hh.symm
    exact hne ((ZMod.val_natCast_of_lt hr').symm.trans (congrArg ZMod.val hc))
  · intro hn
    exact (hn (Finset.mem_range.mpr (ZMod.val_lt _))).elim

theorem grid_col_delta_sum (n r : ℕ) [NeZero n] (v : ZMod n × ZMod n) :
    (∑ s ∈ Finset.range n, intPointDelta (-(r : ZMod n),-(s : ZMod n)) v) =
      intPointDelta (-(r : ZMod n)) v.1 := by
  classical
  rw [Finset.sum_eq_single (-v.2).val]
  · simp [intPointDelta,Prod.ext_iff]
  · intro s hs hne
    unfold intPointDelta
    apply if_neg
    intro he
    have hh := congrArg Prod.snd he
    have hs' : s<n := Finset.mem_range.mp hs
    have hc : (s : ZMod n) = -v.2 := by simpa using congrArg Neg.neg hh.symm
    exact hne ((ZMod.val_natCast_of_lt hs').symm.trans (congrArg ZMod.val hc))
  · intro hn
    exact (hn (Finset.mem_range.mpr (ZMod.val_lt _))).elim

noncomputable def gridRelationLattice (n : ℕ) [NeZero n] :
    AddSubgroup (((ZMod n × ZMod n) → ℤ) × ((ZMod n × ZMod n) → ℤ)) :=
  (analyticRelationLattice n).map (binaryEdgeArray n).toAddMonoidHom

theorem grid_xaxis_relation (n : ℕ) [NeZero n] (a : ZMod n) :
    gridXAxis n (intPointDelta a) ∈ gridRelationLattice n := by
  classical
  let s := (-a).val
  have hs : -(s : ZMod n) = a := by simp [s,ZMod.natCast_zmod_val]
  let e : Edges (Binary.A n) 2 :=
    ∑ r ∈ Finset.range n, FreeAbelianGroup.of (Binary.pos n r s,(0 : Fin 2))
  have ht := all_power_rows_mem (Binary.P n) Binary.secW Binary.sec_proj n
    Binary.x (Binary.Y n ^ s)
  have he : (trace (Binary.P n) (Binary.x^n)).cost (Binary.Y n^s) = e := by
    dsimp [e]
    rw [power_trace_as_norm, translatedNorm_sum_apply, generator_trace]
    apply Finset.sum_congr rfl
    intro r _
    rw [shiftEdges, FreeAbelianGroup.lift_apply_of]
    simp [Binary.pos, mul_comm]
  rw [he] at ht
  have hm : e ∈ analyticRelationLattice n := by
    change e ∈ AddSubgroup.closure _
    rw [← cycleRelations_eq_allNormCycles (Binary.P n) Binary.secW Binary.sec_proj n]
    exact ht
  refine ⟨e,hm,?_⟩
  dsimp [e]
  simp_rw [map_sum,binaryEdgeArray_basis_x,binaryNegGrid_pos]
  apply Prod.ext
  · funext v
    simp only [Finset.sum_apply,Prod.fst_sum]
    change (∑ r ∈ Finset.range n, intPointDelta (-(r : ZMod n),-(s : ZMod n)) v) =
      intPointDelta a v.2
    rw [grid_row_delta_sum,hs]
  · simp [gridXAxis,Prod.snd_sum]

#print axioms grid_xaxis_relation

theorem grid_yaxis_relation (n : ℕ) [NeZero n] (a : ZMod n) :
    gridYAxis n (intPointDelta a) ∈ gridRelationLattice n := by
  classical
  let r := (-a).val
  have hr : -(r : ZMod n) = a := by simp [r,ZMod.natCast_zmod_val]
  let e : Edges (Binary.A n) 2 :=
    ∑ s ∈ Finset.range n, FreeAbelianGroup.of (Binary.pos n r s,(1 : Fin 2))
  have ht := all_power_rows_mem (Binary.P n) Binary.secW Binary.sec_proj n
    Binary.y (Binary.X n ^ r)
  have he : (trace (Binary.P n) (Binary.y^n)).cost (Binary.X n^r) = e := by
    dsimp [e]
    rw [power_trace_as_norm, translatedNorm_sum_apply, generator_trace]
    apply Finset.sum_congr rfl
    intro s _
    rw [shiftEdges, FreeAbelianGroup.lift_apply_of]
    simp [Binary.pos]
  rw [he] at ht
  have hm : e ∈ analyticRelationLattice n := by
    change e ∈ AddSubgroup.closure _
    rw [← cycleRelations_eq_allNormCycles (Binary.P n) Binary.secW Binary.sec_proj n]
    exact ht
  refine ⟨e,hm,?_⟩
  dsimp [e]
  simp_rw [map_sum,binaryEdgeArray_basis_y,binaryNegGrid_pos]
  apply Prod.ext
  · simp [gridYAxis,Prod.fst_sum]
  · funext v
    simp only [Finset.sum_apply,Prod.snd_sum]
    change (∑ s ∈ Finset.range n, intPointDelta (-(r : ZMod n),-(s : ZMod n)) v) =
      intPointDelta a v.1
    rw [grid_col_delta_sum,hr]

#print axioms grid_yaxis_relation


/-- Every n-fold translated norm of a genuine array cycle belongs to the
actual Burnside relation lattice. -/
theorem grid_norm_cycle_relation (n : ℕ) [NeZero n] (t g : Binary.A n)
    (f : ((ZMod n × ZMod n) → ℤ) × ((ZMod n × ZMod n) → ℤ))
    (hf : f ∈ (gridIntBoundary n).ker) :
    (∑ j ∈ Finset.range n,
      shiftArrayPair (Binary.xy t + j • Binary.xy g) f) ∈ gridRelationLattice n := by
  have hf' : f ∈ (analyticCycleLattice n).map (binaryEdgeArray n).toAddMonoidHom := by
    rw [grid_cycleLattice_transport]
    exact hf
  obtain ⟨e, he, heq⟩ := hf'
  refine ⟨translatedNorm t g n e, ?_, ?_⟩
  · change translatedNorm t g n e ∈ AddSubgroup.closure _
    rw [← cycleRelations_eq_allNormCycles (Binary.P n) Binary.secW Binary.sec_proj n]
    exact norm_mem_cycleRelations (Binary.P n) Binary.secW Binary.sec_proj n t g e he
  · change binaryEdgeArray n (translatedNorm t g n e) = _
    have heq' : binaryEdgeArray n e = f := heq
    rw [binaryEdgeArray_translatedNorm, heq']

#print axioms grid_norm_cycle_relation


/-- Surjectivity reflects the cycle equation as well as preserving it. -/
theorem grid_cycle_pullback_iff
    (n m : ℕ) [NeZero n] [NeZero m]
    (π : (ZMod n × ZMod n) →+ (ZMod m × ZMod m))
    (hx : π (1,0) = (1,0)) (hy : π (0,1) = (0,1))
    (hπ : Function.Surjective π)
    (f : ((ZMod m × ZMod m) → ℤ) × ((ZMod m × ZMod m) → ℤ)) :
    gridEdgePullback π f ∈ (gridIntBoundary n).ker ↔ f ∈ (gridIntBoundary m).ker := by
  constructor
  · intro hf
    change gridIntBoundary m f = 0
    funext y
    obtain ⟨x,rfl⟩ := hπ y
    have hz : gridIntBoundary n (gridEdgePullback π f) = 0 := hf
    rw [grid_boundary_pullback n m π hx hy] at hz
    simpa using congrFun hz x
  · exact grid_cycle_pullback n m π hx hy f

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem reducePlane_cycle_pullback_iff (p k : ℕ) [Fact p.Prime]
    (f : ((ZMod (p^k) × ZMod (p^k)) → ℤ) × ((ZMod (p^k) × ZMod (p^k)) → ℤ)) :
    gridEdgePullback (reducePlane p k) f ∈ (gridIntBoundary (p^(k+1))).ker ↔
      f ∈ (gridIntBoundary (p^k)).ker := by
  apply grid_cycle_pullback_iff
  · simp [reducePlane]
  · simp [reducePlane]
  · exact reducePlane_surjective p k

#print axioms grid_cycle_pullback_iff
#print axioms reducePlane_cycle_pullback_iff


theorem grid_xaxis_pullback_relation (n m : ℕ) [NeZero n]
    (ρ : ZMod n → ZMod m) (a : ZMod m) :
    gridEdgePullback (fun v => (ρ v.1,ρ v.2)) (gridXAxis m (intPointDelta a))
      ∈ gridRelationLattice n := by
  classical
  rw [grid_xaxis_pullback]
  apply AddSubgroup.sum_mem
  intro b _
  by_cases h : ρ b = a
  · simpa [h] using grid_xaxis_relation n b
  · simp [h]

theorem grid_yaxis_pullback_relation (n m : ℕ) [NeZero n]
    (ρ : ZMod n → ZMod m) (a : ZMod m) :
    gridEdgePullback (fun v => (ρ v.1,ρ v.2)) (gridYAxis m (intPointDelta a))
      ∈ gridRelationLattice n := by
  classical
  rw [grid_yaxis_pullback]
  apply AddSubgroup.sum_mem
  intro b _
  by_cases h : ρ b = a
  · simpa [h] using grid_yaxis_relation n b
  · simp [h]

#print axioms grid_xaxis_pullback_relation
#print axioms grid_yaxis_pullback_relation


/-- The boundary of every elementary square chain vanishes. -/
theorem gridCurl_boundary_zero (n : ℕ) [NeZero n]
    (f : (ZMod n × ZMod n) → ℤ) :
    gridIntBoundary n (gridCurl n f) = 0 := by
  funext v
  change (f (v+(1,0)+(0,1)) - f (v+(1,0)) -
    (f (v+(0,1)) - f v)) +
    (-(f (v+(0,1)+(1,0)) - f (v+(0,1))) -
      (-(f (v+(1,0)) - f v))) = 0
  have he : v+(1,0)+(0,1)=v+(0,1)+(1,0) := by abel
  rw [he]
  abel

theorem grid_square_norm_relation (n : ℕ) [NeZero n]
    (t g : Binary.A n) (a : ZMod n × ZMod n) :
    (∑ j ∈ Finset.range n,
      shiftArrayPair (Binary.xy t + j • Binary.xy g) (gridCurl n (intPointDelta a)))
      ∈ gridRelationLattice n := by
  apply grid_norm_cycle_relation
  exact gridCurl_boundary_zero n (intPointDelta a)

#print axioms gridCurl_boundary_zero
#print axioms grid_square_norm_relation

#print axioms grid_square_pullback

#print axioms grid_cycle_pullback
#print axioms periodic_pullback_norm_sum
#print axioms norm_sum_multiple_of_order

end BurnsideRankTwo
