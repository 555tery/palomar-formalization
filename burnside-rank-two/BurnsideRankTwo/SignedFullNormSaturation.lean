module

public import BurnsideRankTwo.SignedScalarSaturation
public import BurnsideRankTwo.InflatedNormLattice

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem weightedNormLattice_le_primitive_periodic (p k : ℕ) [Fact p.Prime] :
    weightedNormLattice (p^(k+1)) (cyclicNormFamily (NormPlane p (k+1))) ≤
      directionSum (directionLine (R := ZMod (p^(k+1)))) ⊔
        periodicFunctions (reducePlane p k) := by
  classical
  rw [weightedNormLattice,AddSubgroup.closure_le]
  rintro _ ⟨K,⟨v,rfl⟩,a,rfl⟩
  let K := AddSubgroup.zmultiples v
  let C := normCorrection (p^(k+1)) directionLine K
  let P := ∑ i : Direction p k, selectedPrimitive directionLine K i
  have hc : InvariantUnder (reducePlane p k).ker C := by
    rw [← deepestPlane_eq_ker p k Fact.out]
    exact rank_two_weighted_correction_periodic p k K (cyclic_pair_divides_exponent _ v)
  have hp : P ∈ directionSum (directionLine (R := ZMod (p^(k+1)))) :=
    selectedPrimitive_sum_mem directionLine K
  have hc' := translate_invariant (reducePlane p k).ker C hc a
  have hC : translateArray a C ∈ periodicFunctions (reducePlane p k) := by
    intro x t ht
    exact hc' x t (show t ∈ (reducePlane p k).ker from ht)
  have hP : translateArray a P ∈ directionSum (directionLine (R := ZMod (p^(k+1)))) :=
    directionSum_translate _ _ _ hp
  apply AddSubgroup.mem_sup.mpr
  refine ⟨translateArray a P,hP,translateArray a C,hC,?_⟩
  funext x
  change P (x+a) + C (x+a) = weightedNorm (p^(k+1)) K (x+a)
  change P (x+a) + (weightedNorm (p^(k+1)) K (x+a)-P (x+a)) = _
  abel

theorem signedScalarQProjection_full_norm_map (p k : ℕ) [Fact p.Prime] :
    (weightedNormLattice (p^(k+1)) (cyclicNormFamily (NormPlane p (k+1)))).map
        (signedScalarQProjection p k) =
      (directionSum (directionLine (R := ZMod (p^(k+1))))).map (signedScalarQProjection p k) := by
  apply le_antisymm _
    (AddSubgroup.map_mono (primitive_le_full_norms p k Fact.out))
  rintro _ ⟨f,hf,rfl⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp (weightedNormLattice_le_primitive_periodic p k hf)
  refine ⟨x,hx,?_⟩
  have hz : y ∈ (signedScalarQProjection p k).ker := by
    rw [signedScalarQProjection_ker p k]
    exact hy
  rw [map_add,show signedScalarQProjection p k y=0 from hz,add_zero]

#print axioms signedScalarQProjection_full_norm_map

end BurnsideRankTwo
