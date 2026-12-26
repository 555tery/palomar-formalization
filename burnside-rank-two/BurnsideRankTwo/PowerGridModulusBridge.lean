module

public import BurnsideRankTwo.GridCoefficientBridge
public import BurnsideRankTwo.InflatedNormLattice

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088 GridContraction ChainCoordinates

def castZModAdd {m n : ℕ} (h : m=n) : ZMod m ≃+ ZMod n := by
  subst n
  exact AddEquiv.refl _

theorem castZModAdd_natCast {m n : ℕ} (h : m=n) (a : ℕ) :
    castZModAdd h (a : ZMod m)=(a : ZMod n) := by
  subst n
  rfl

def castGridPlane {m n : ℕ} (h : m=n) : (ZMod m × ZMod m) ≃+ (ZMod n × ZMod n) :=
  (castZModAdd h).prodCongr (castZModAdd h)

def castGridFamily {m n : ℕ} (h : m=n)
    (S : Set (AddSubgroup (ZMod m × ZMod m))) : Set (AddSubgroup (ZMod n × ZMod n)) := by
  subst n
  exact S

theorem castGridFamily_cyclic_range {X : Type*} {m n : ℕ} (h : m=n)
    (f : X → ZMod m × ZMod m) :
    castGridFamily h (Set.range (fun x => AddSubgroup.zmultiples (f x))) =
      Set.range (fun x => AddSubgroup.zmultiples (castGridPlane h (f x))) := by
  subst n
  rfl

def gridCycleCast {m n : ℕ} (h : m=n) :
    (edgeBoundary (gridProjection m)).ker ≃+ (edgeBoundary (gridProjection n)).ker := by
  subst n
  exact AddEquiv.refl _

theorem gridCycleCast_weighted_left_iff {m n : ℕ} [NeZero m] [NeZero n] (h : m=n)
    (t : ℕ) (S : Set (AddSubgroup (ZMod m × ZMod m)))
    (z : (edgeBoundary (gridProjection m)).ker) :
    (gridSignedEdgeArray n (gridCycleCast h z).val).1 ∈ weightedNormLattice t (castGridFamily h S) ↔
      (gridSignedEdgeArray m z.val).1 ∈ weightedNormLattice t S := by
  subst n
  rfl

theorem gridCycleCast_weighted_right_iff {m n : ℕ} [NeZero m] [NeZero n] (h : m=n)
    (t : ℕ) (S : Set (AddSubgroup (ZMod m × ZMod m)))
    (z : (edgeBoundary (gridProjection m)).ker) :
    (gridSignedEdgeArray n (gridCycleCast h z).val).2 ∈ weightedNormLattice t (castGridFamily h S) ↔
      (gridSignedEdgeArray m z.val).2 ∈ weightedNormLattice t S := by
  subst n
  rfl

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem cast_inflateNormPlane_eq_scaleEmbed (p k : ℕ) [Fact p.Prime]
    (x : NormPlane p k) :
    castGridPlane (pow_succ' p k) (inflateNormPlane p k Fact.out x) =
      (scaleEmbed p (p^k) (Multiplicative.ofAdd x)).toAdd := by
  apply Prod.ext
  · change castZModAdd (pow_succ' p k) ((p*x.1.val : ℕ) : ZMod (p^(k+1))) =
      ((p*x.1.val : ℕ) : ZMod (p*p^k))
    exact castZModAdd_natCast _ _
  · change castZModAdd (pow_succ' p k) ((p*x.2.val : ℕ) : ZMod (p^(k+1))) =
      ((p*x.2.val : ℕ) : ZMod (p*p^k))
    exact castZModAdd_natCast _ _

theorem cast_inflatedCyclicFamily_eq_scaleEmbed (p k : ℕ) [Fact p.Prime] :
    castGridFamily (pow_succ' p k) (inflatedCyclicFamily p k Fact.out) =
      Set.range (fun g : Grid (p^k) => AddSubgroup.zmultiples (scaleEmbed p (p^k) g).toAdd) := by
  unfold inflatedCyclicFamily
  rw [castGridFamily_cyclic_range]
  ext K
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨Multiplicative.ofAdd x, (congrArg AddSubgroup.zmultiples
      (cast_inflateNormPlane_eq_scaleEmbed p k x)).symm⟩
  · rintro ⟨g,rfl⟩
    exact ⟨g.toAdd,congrArg AddSubgroup.zmultiples
      (cast_inflateNormPlane_eq_scaleEmbed p k g.toAdd)⟩

theorem grid_cycle_inflated_induced (p k : ℕ) [Fact p.Prime]
    (z : (edgeBoundary (gridProjection (p^(k+1)))).ker)
    (hx : (gridSignedEdgeArray (p^(k+1)) z.val).1 ∈
      weightedNormLattice (p^k) (inflatedCyclicFamily p k Fact.out))
    (hy : (gridSignedEdgeArray (p^(k+1)) z.val).2 ∈
      weightedNormLattice (p^k) (inflatedCyclicFamily p k Fact.out)) :
    gridCycleCast (pow_succ' p k) z ∈ fineInducedIntersection p (p^k) := by
  apply (fineInducedIntersection_iff_signed_arrays p (p^k) _).2
  rw [← cast_inflatedCyclicFamily_eq_scaleEmbed p k]
  exact ⟨(gridCycleCast_weighted_left_iff (pow_succ' p k) (p^k) _ z).2 hx,
    (gridCycleCast_weighted_right_iff (pow_succ' p k) (p^k) _ z).2 hy⟩

noncomputable def binaryToGridCycle (n : ℕ) [NeZero n]
    (e : Edges (Binary.A n) 2) (he : e ∈ analyticCycleLattice n) :
    (edgeBoundary (gridProjection n)).ker :=
  ⟨edgeRelabel (binaryGridMulEquiv n) 2 e, by
    rw [← binary_analyticCycleLattice_map_grid]
    exact ⟨e,he,rfl⟩⟩

theorem binary_cycle_inflated_induced (p k : ℕ) [Fact p.Prime]
    (e : Edges (Binary.A (p^(k+1))) 2) (he : e ∈ analyticCycleLattice (p^(k+1)))
    (hx : (binaryEdgeArray (p^(k+1)) e).1 ∈
      weightedNormLattice (p^k) (inflatedCyclicFamily p k Fact.out))
    (hy : (binaryEdgeArray (p^(k+1)) e).2 ∈
      weightedNormLattice (p^k) (inflatedCyclicFamily p k Fact.out)) :
    gridCycleCast (pow_succ' p k) (binaryToGridCycle (p^(k+1)) e he) ∈
      fineInducedIntersection p (p^k) := by
  apply grid_cycle_inflated_induced p k
  · change (gridSignedEdgeArray (p^(k+1)) (edgeRelabel (binaryGridMulEquiv (p^(k+1))) 2 e)).1 ∈ _
    rw [gridSignedEdgeArray_relabel]
    exact hx
  · change (gridSignedEdgeArray (p^(k+1)) (edgeRelabel (binaryGridMulEquiv (p^(k+1))) 2 e)).2 ∈ _
    rw [gridSignedEdgeArray_relabel]
    exact hy

#print axioms cast_inflatedCyclicFamily_eq_scaleEmbed
#print axioms binary_cycle_inflated_induced

end BurnsideRankTwo
