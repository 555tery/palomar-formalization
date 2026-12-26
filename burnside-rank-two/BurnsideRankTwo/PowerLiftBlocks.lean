module

public import BurnsideRankTwo.PowerRows
public import BurnsideRankTwo.PeriodicLiftNorm
public import BurnsideRankTwo.EdgeArrayShift

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088
open scoped BigOperators

theorem power_trace_period_blocks {D : Type} [Group D] {d : ℕ}
    (P : Words d →* D) (w : Words d) (m q : ℕ) (t : D) :
    (trace P (w^(m*q))).cost t =
      ∑ j ∈ Finset.range q, (trace P (w^m)).cost (t*(P w)^(m*j)) := by
  rw [pow_mul]
  change C P (AddMonoidHom.id (Edges D d)) t ((w^m)^q) = _
  rw [cpow]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_pow, ← pow_mul]
  rfl

theorem power_trace_period_blocks_mem (n : ℕ) [NeZero n]
    (m q : ℕ) (hn : m*q=n) (w : Words 2) (t : Binary.A n) :
    (∑ j ∈ Finset.range q,
      (trace (Binary.P n) (w^m)).cost (t*((Binary.P n) w)^(m*j))) ∈
        analyticRelationLattice n := by
  rw [← power_trace_period_blocks, hn]
  rw [analyticRelationLattice, ← cycleRelations_eq_allNormCycles
    (Binary.P n) Binary.secW Binary.sec_proj n]
  exact all_power_rows_mem (Binary.P n) Binary.secW Binary.sec_proj n w t

theorem power_trace_finite_orbits_mem (n : ℕ) [NeZero n]
    (m q : ℕ) (hn : m*q=n) (w : Words 2) (T : Finset (Binary.A n)) :
    (∑ t ∈ T, ∑ j ∈ Finset.range q,
      (trace (Binary.P n) (w^m)).cost (t*((Binary.P n) w)^(m*j))) ∈
        analyticRelationLattice n := by
  apply AddSubgroup.sum_mem
  intro t ht
  exact power_trace_period_blocks_mem n m q hn w t

/-- The actual array pullback intertwines all translations of the
covering and covered torus, including translations by word displacements. -/
theorem gridEdgePullback_shift_pair {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] (π : A →+ B) (t : A)
    (f : (B → ℤ) × (B → ℤ)) :
    gridEdgePullback π (shiftArrayPair (π t) f) =
      shiftArrayPair t (gridEdgePullback π f) := by
  apply Prod.ext <;> funext x <;>
    simp [gridEdgePullback,shiftArrayPair,map_add]

theorem gridEdgePullback_shift_norm {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] (π : A →+ B) (t g : A)
    (f : (B → ℤ) × (B → ℤ)) (m : ℕ) :
    gridEdgePullback π (∑ j ∈ Finset.range m,
      shiftArrayPair (π t+j • π g) f) =
        ∑ j ∈ Finset.range m,
          shiftArrayPair (t+j • g) (gridEdgePullback π f) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← map_nsmul, ← map_add, gridEdgePullback_shift_pair]

#print axioms gridEdgePullback_shift_pair
#print axioms gridEdgePullback_shift_norm

/-- On actual x/y edge generators, pullback is the sum of edge deltas
over the covering fibre. -/
theorem gridEdgePullback_basis_x (n m : ℕ) [NeZero n] [NeZero m]
    (π : (ZMod n × ZMod n) → (ZMod m × ZMod m))
    (b : Binary.A m) :
    (gridEdgePullback π (binaryEdgeArray m (FreeAbelianGroup.of (b,(0 : Fin 2))))).1 =
      ∑ a : ZMod n × ZMod n, if π a = binaryNegGrid m b then intPointDelta a else 0 := by
  rw [binaryEdgeArray_basis_x]
  exact grid_delta_pullback π (binaryNegGrid m b)

theorem gridEdgePullback_basis_y (n m : ℕ) [NeZero n] [NeZero m]
    (π : (ZMod n × ZMod n) → (ZMod m × ZMod m))
    (b : Binary.A m) :
    (gridEdgePullback π (binaryEdgeArray m (FreeAbelianGroup.of (b,(1 : Fin 2))))).2 =
      ∑ a : ZMod n × ZMod n, if π a = binaryNegGrid m b then intPointDelta a else 0 := by
  rw [binaryEdgeArray_basis_y]
  exact grid_delta_pullback π (binaryNegGrid m b)

#print axioms gridEdgePullback_basis_x
#print axioms gridEdgePullback_basis_y

/-- Exact power-chain pullback, reduced to the pullback of its one-word
path. The compatibility equations are the two torus reduction identities. -/
theorem lower_power_pullback_as_norm (n m : ℕ) [NeZero n] [NeZero m]
    (π : (ZMod n × ZMod n) →+ (ZMod m × ZMod m))
    (t : Binary.A n) (b : Binary.A m) (w : Words 2)
    (ht : π (Binary.xy t) = Binary.xy b)
    (hg : π (Binary.xy ((Binary.P n) w)) = Binary.xy ((Binary.P m) w)) :
    gridEdgePullback π (binaryEdgeArray m ((trace (Binary.P m) (w^m)).cost b)) =
      ∑ j ∈ Finset.range m,
        shiftArrayPair (Binary.xy t+j • Binary.xy ((Binary.P n) w))
          (gridEdgePullback π (binaryEdgeArray m ((trace (Binary.P m) w).cost 1))) := by
  rw [trace_power_eq_translatedNorm, binaryEdgeArray_translatedNorm, ← ht, ← hg,
    gridEdgePullback_shift_norm]

#print axioms lower_power_pullback_as_norm

/-- If the pullback of a lower power chain is partitioned into complete
upper displacement orbits, each orbit is an actual upper power relation.
The separate geometric fibre-partition identity is not assumed elsewhere. -/
theorem power_pullback_mem_of_orbit_partition (n m q : ℕ)
    [NeZero n] [NeZero m] (hn : m*q=n) (w : Words 2) (b : Binary.A m)
    (π : (ZMod n × ZMod n) → (ZMod m × ZMod m))
    (T : Finset (Binary.A n))
    (hpartition :
      gridEdgePullback π (binaryEdgeArray m ((trace (Binary.P m) (w^m)).cost b)) =
        ∑ t ∈ T, ∑ j ∈ Finset.range q,
          binaryEdgeArray n ((trace (Binary.P n) (w^m)).cost
            (t*((Binary.P n) w)^(m*j)))) :
    gridEdgePullback π (binaryEdgeArray m ((trace (Binary.P m) (w^m)).cost b)) ∈
      (analyticRelationLattice n).map (binaryEdgeArray n).toAddMonoidHom := by
  rw [hpartition]
  refine ⟨∑ t ∈ T, ∑ j ∈ Finset.range q,
    (trace (Binary.P n) (w^m)).cost (t*((Binary.P n) w)^(m*j)),
      power_trace_finite_orbits_mem n m q hn w T, ?_⟩
  simp

#print axioms power_pullback_mem_of_orbit_partition

#print axioms power_trace_finite_orbits_mem

#print axioms power_trace_period_blocks
#print axioms power_trace_period_blocks_mem

end BurnsideRankTwo
