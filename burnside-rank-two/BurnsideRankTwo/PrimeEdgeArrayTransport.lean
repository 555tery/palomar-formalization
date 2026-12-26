module

public import BurnsideRankTwo.AnalyticPresentation
public import BurnsideRankTwo.PrimeIntBoundaryCore
public import BurnsideRankTwo.PrimeGraphArithmetic
public import BurnsideRankTwo.EdgeArrayEquiv

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088

variable (p : ℕ) [Fact p.Prime]

theorem binaryVertexArray_of (a : Binary.A p) :
    binaryVertexArray p (FreeAbelianGroup.of a) =
      primePointDelta p (binaryNegGrid p a) := by
  simpa [primePointDelta,intPointDelta] using binaryVertexArray_basis p a

theorem binaryEdgeArray_of_x (a : Binary.A p) :
    binaryEdgeArray p (FreeAbelianGroup.of (a,(0 : Fin 2))) =
      (primePointDelta p (binaryNegGrid p a),0) := by
  simpa [primePointDelta,intPointDelta] using binaryEdgeArray_basis_x p a

theorem binaryEdgeArray_of_y (a : Binary.A p) :
    binaryEdgeArray p (FreeAbelianGroup.of (a,(1 : Fin 2))) =
      (0,primePointDelta p (binaryNegGrid p a)) := by
  simpa [primePointDelta,intPointDelta] using binaryEdgeArray_basis_y p a

theorem negGrid_mul_x (a : Binary.A p) :
    binaryNegGrid p (a*Binary.X p) = binaryNegGrid p a-(1,0) := by
  change -Binary.xy (a*Binary.X p) = -(Binary.xy a)-(1,0)
  rw [Binary.xy_mul,Binary.xy_X]
  abel

theorem negGrid_mul_y (a : Binary.A p) :
    binaryNegGrid p (a*Binary.Y p) = binaryNegGrid p a-(0,1) := by
  change -Binary.xy (a*Binary.Y p) = -(Binary.xy a)-(0,1)
  rw [Binary.xy_mul,Binary.xy_Y]
  abel

theorem prime_edgeBoundary_transport (e : Edges (Binary.A p) 2) :
    binaryVertexArray p (edgeBoundary (Binary.P p) e) =
      primeIntBoundary p (binaryEdgeArray p e) := by
  induction e using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg z hz => rw [map_neg,map_neg,map_neg,map_neg,hz]
  | add z w hz hw => rw [map_add,map_add,map_add,map_add,hz,hw]
  | of z =>
    obtain ⟨a,i⟩ := z
    fin_cases i
    · rw [binaryEdgeArray_of_x]
      change binaryVertexArray p (edgeBoundary (Binary.P p) (FreeAbelianGroup.of (a,(0 : Fin 2)))) =
        primeIntShiftDiff p (1,0) (primePointDelta p (binaryNegGrid p a)) + primeIntShiftDiff p (0,1) 0
      rw [map_zero,add_zero,pointDelta_shiftDiff,edgeBoundary,FreeAbelianGroup.lift_apply_of,
        map_sub,binaryVertexArray_of,binaryVertexArray_of]
      exact congrArg (fun x => primePointDelta p x-primePointDelta p (binaryNegGrid p a)) (negGrid_mul_x p a)
    · rw [binaryEdgeArray_of_y]
      change binaryVertexArray p (edgeBoundary (Binary.P p) (FreeAbelianGroup.of (a,(1 : Fin 2)))) =
        primeIntShiftDiff p (1,0) 0 + primeIntShiftDiff p (0,1) (primePointDelta p (binaryNegGrid p a))
      rw [map_zero,zero_add,pointDelta_shiftDiff,edgeBoundary,FreeAbelianGroup.lift_apply_of,
        map_sub,binaryVertexArray_of,binaryVertexArray_of]
      exact congrArg (fun x => primePointDelta p x-primePointDelta p (binaryNegGrid p a)) (negGrid_mul_y p a)

theorem prime_cycleLattice_transport :
    (analyticCycleLattice p).map (binaryEdgeArray p).toAddMonoidHom = (primeIntBoundary p).ker := by
  ext f
  constructor
  · rintro ⟨e,he,rfl⟩
    change primeIntBoundary p (binaryEdgeArray p e)=0
    rw [← prime_edgeBoundary_transport,show edgeBoundary (Binary.P p) e=0 from he,map_zero]
  · intro hf
    obtain ⟨e,rfl⟩ := (binaryEdgeArray p).surjective f
    refine ⟨e,?_,rfl⟩
    change edgeBoundary (Binary.P p) e=0
    apply (binaryVertexArray p).injective
    rw [map_zero,prime_edgeBoundary_transport]
    exact hf

theorem prime_analytic_cycle_index_of_transport
    (hscalar : (primeLineLattice p).index = p^(p*(p-1)/2))
    (hboundary : (primeIntBoundaryLattice p).relIndex (primeIntBoundary p).range =
      p^(p*p-1-p*(p-1)/2))
    (hrelation : (analyticRelationLattice p).map (binaryEdgeArray p).toAddMonoidHom =
      ((primeLineLattice p).prod (primeLineLattice p)) ⊓ (primeIntBoundary p).ker) :
    (analyticRelationLattice p).relIndex (analyticCycleLattice p) =
      p^((p-1)*(p-2)/2) := by
  rw [← AddSubgroup.relIndex_map_map_of_injective _ _ (binaryEdgeArray p).injective,
    hrelation,prime_cycleLattice_transport]
  exact prime_graph_index_from_boundary (primeIntBoundary p) (primeLineLattice p) _
    p (Fact.out : p.Prime).two_le hscalar hboundary rfl

#print axioms prime_edgeBoundary_transport
#print axioms prime_cycleLattice_transport
#print axioms prime_analytic_cycle_index_of_transport

end BurnsideRankTwo
