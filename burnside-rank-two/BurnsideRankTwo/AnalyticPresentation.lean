module

public import BurnsideRankTwo.Presentation
public import BurnsideRankTwo.CycleGenerators

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088

abbrev analyticCycleLattice (n : ℕ) : AddSubgroup (Edges (Binary.A n) 2) :=
  (edgeBoundary (Binary.P n)).ker

def analyticRelationLattice (n : ℕ) [NeZero n] : AddSubgroup (Edges (Binary.A n) 2) :=
  AddSubgroup.closure
    (Set.range (fun z : Binary.A n × Binary.A n =>
      (trace (Binary.P n) (Binary.secW z.2 ^ n)).cost z.1) ∪
      allNormCycles (Binary.P n) n)

theorem analyticRelationLattice_le (n : ℕ) [NeZero n] :
    analyticRelationLattice n ≤ analyticCycleLattice n := by
  rw [analyticRelationLattice, ← cycleRelations_eq_allNormCycles
    (Binary.P n) Binary.secW Binary.sec_proj n]
  exact cycleRelations_le_cycles (Binary.P n) Binary.secW Binary.sec_proj n Binary.torsion

theorem order_eq_analytic_index (n : ℕ) [NeZero n] :
    Nat.card (H 2 n 2) =
      n * n * (analyticRelationLattice n).relIndex (analyticCycleLattice n) := by
  rw [Binary.metabelian]
  change n * n * (AddSubgroup.closure (rows (Binary.P n) Binary.secW n)).index = _
  rw [rows_index_eq_relations (Binary.P n) Binary.secW Binary.sec_proj
    Binary.sec_one n Binary.torsion]
  rw [cycleRelations_eq_allNormCycles (Binary.P n) Binary.secW Binary.sec_proj n]
  rfl

#print axioms order_eq_analytic_index

end BurnsideRankTwo
