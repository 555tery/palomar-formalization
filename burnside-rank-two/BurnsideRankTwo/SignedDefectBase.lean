module

public import BurnsideRankTwo.SignedDefectAssembly
public import BurnsideRankTwo.GridCoefficientBridge
public import BurnsideRankTwo.PrimeGraphDefect
public import BurnsideRankTwo.BaseCases

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem actual_relation_le_signedFullNormCycles (p k : ℕ) [Fact p.Prime] :
    analyticRelationLattice (p^(k+1)) ≤ signedFullNormCycles p k := by
  intro e he
  exact analyticRelationLattice_mem_binary_full_norm (p^(k+1)) e he

theorem prime_actual_signedFullNormCycles_eq (p : ℕ) [Fact p.Prime] :
    analyticRelationLattice (p^(0+1)) = signedFullNormCycles p 0 := by
  apply le_antisymm (actual_relation_le_signedFullNormCycles p 0)
  intro e he
  exact prime_graph_defect_vanishes p e he.1 he.2.1 he.2.2

theorem exponent_one_analyticRelation_eq_cycle :
    analyticRelationLattice 1 = analyticCycleLattice 1 := by
  exact le_antisymm (analyticRelationLattice_le 1)
    (AddSubgroup.relIndex_eq_one.mp exponent_one_cycle_index)

theorem exponent_zero_graph_defect_vanishes (p : ℕ) [Fact p.Prime]
    (e : Edges (Binary.A (p^0)) 2)
    (he : e ∈ analyticCycleLattice (p^0)) :
    e ∈ analyticRelationLattice (p^0) := by
  change e ∈ analyticRelationLattice 1
  rw [exponent_one_analyticRelation_eq_cycle]
  exact he

#print axioms actual_relation_le_signedFullNormCycles
#print axioms prime_actual_signedFullNormCycles_eq
#print axioms exponent_zero_graph_defect_vanishes

end BurnsideRankTwo
