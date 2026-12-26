module

public import BurnsideRankTwo.GraphInducedRelations
public import BurnsideRankTwo.AnalyticPresentation

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088 GridContraction ChainCoordinates
open scoped BigOperators

variable {D E : Type} [Group D] [Group E] {d : ℕ}

def edgeRelabel (e : D ≃* E) (d : ℕ) : Edges D d ≃+ Edges E d :=
  ChainCoordinates.relabel (Equiv.prodCongr e.toEquiv (Equiv.refl (Fin d)))

def vertexRelabel (e : D ≃* E) : FreeAbelianGroup D ≃+ FreeAbelianGroup E :=
  ChainCoordinates.relabel e.toEquiv

theorem edgeRelabel_of (e : D ≃* E) (a : D) (i : Fin d) :
    edgeRelabel e d (FreeAbelianGroup.of (a,i)) = FreeAbelianGroup.of (e a,i) := by
  simp [edgeRelabel,ChainCoordinates.relabel,FreeAbelianGroup.map_of_apply]

theorem vertexRelabel_of (e : D ≃* E) (a : D) :
    vertexRelabel e (FreeAbelianGroup.of a) = FreeAbelianGroup.of (e a) := by
  simp [vertexRelabel,ChainCoordinates.relabel,FreeAbelianGroup.map_of_apply]

theorem edgeRelabel_trace (e : D ≃* E) (p : Words d →* D)
    (a : D) (w : Words d) :
    edgeRelabel e d ((trace p w).cost a) =
      (trace (e.toMonoidHom.comp p) w).cost (e a) := by
  let f := (edgeRelabel e d).toAddMonoidHom
  let q := e.toMonoidHom.comp p
  let T := fun b v => C p f b v - C q (AddMonoidHom.id (Edges E d)) (e b) v
  apply sub_eq_zero.mp
  apply extend p T _ _ w a
  · intro b u v
    simp only [T,cmul,q,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,map_mul]
    abel
  · intro b i
    simp [T,cgen,f,edgeRelabel_of]

theorem edgeRelabel_boundary (e : D ≃* E) (p : Words d →* D) (z : Edges D d) :
    edgeBoundary (e.toMonoidHom.comp p) (edgeRelabel e d z) =
      vertexRelabel e (edgeBoundary p z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of z =>
    obtain ⟨a,i⟩ := z
    simp only [edgeRelabel_of,edgeBoundary,FreeAbelianGroup.lift_apply_of,map_sub,
      vertexRelabel_of,Prod.fst,Prod.snd,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,map_mul]
  | neg z hz => rw [map_neg,map_neg,map_neg,map_neg,hz]
  | add z x hz hx => rw [map_add,map_add,map_add,map_add,hz,hx]

theorem edgeRelabel_cycles (e : D ≃* E) (p : Words d →* D) :
    (edgeBoundary p).ker.map (edgeRelabel e d).toAddMonoidHom =
      (edgeBoundary (e.toMonoidHom.comp p)).ker := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    change edgeBoundary (e.toMonoidHom.comp p) (edgeRelabel e d x)=0
    rw [edgeRelabel_boundary,show edgeBoundary p x=0 from hx,map_zero]
  · intro hz
    obtain ⟨x,rfl⟩ := (edgeRelabel e d).surjective z
    refine ⟨x,?_,rfl⟩
    change edgeBoundary p x=0
    apply (vertexRelabel e).injective
    rw [← edgeRelabel_boundary,map_zero]
    exact hz

theorem edgeRelabel_shift (e : D ≃* E) (t : D) (z : Edges D d) :
    edgeRelabel e d (shiftEdges t z) = shiftEdges (e t) (edgeRelabel e d z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of z =>
    obtain ⟨a,i⟩ := z
    simp only [shiftEdges,FreeAbelianGroup.lift_apply_of,edgeRelabel_of,Prod.fst,Prod.snd,map_mul]
  | neg z hz => rw [map_neg,map_neg,map_neg,map_neg,hz]
  | add z x hz hx => rw [map_add,map_add,map_add,map_add,hz,hx]

theorem edgeRelabel_norm (e : D ≃* E) (t g : D) (n : ℕ) (z : Edges D d) :
    edgeRelabel e d (translatedNorm t g n z) =
      translatedNorm (e t) (e g) n (edgeRelabel e d z) := by
  rw [translatedNorm_sum_apply,translatedNorm_sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [edgeRelabel_shift,map_mul,map_pow]

theorem edgeRelabel_power_image (e : D ≃* E) (p : Words d →* D) (n : ℕ) :
    (edgeRelabel e d) '' Set.range (fun z : D × Words d =>
      (trace p (z.2^n)).cost z.1) =
      Set.range (fun z : E × Words d => (trace (e.toMonoidHom.comp p) (z.2^n)).cost z.1) := by
  ext y
  constructor
  · rintro ⟨_,⟨⟨a,w⟩,rfl⟩,rfl⟩
    exact ⟨(e a,w),(edgeRelabel_trace e p a (w^n)).symm⟩
  · rintro ⟨⟨b,w⟩,rfl⟩
    obtain ⟨a,rfl⟩ := e.surjective b
    exact ⟨(trace p (w^n)).cost a,⟨(a,w),rfl⟩,edgeRelabel_trace e p a (w^n)⟩

theorem edgeRelabel_norm_image (e : D ≃* E) (p : Words d →* D) (n : ℕ) :
    (edgeRelabel e d) '' allNormCycles p n =
      allNormCycles (e.toMonoidHom.comp p) n := by
  ext y
  constructor
  · rintro ⟨_,⟨t,g,c,hc,rfl⟩,rfl⟩
    have hh : edgeRelabel e d c ∈ (edgeBoundary (e.toMonoidHom.comp p)).ker := by
      rw [← edgeRelabel_cycles e p]
      exact ⟨c,hc,rfl⟩
    exact ⟨e t,e g,edgeRelabel e d c,hh,edgeRelabel_norm e t g n c⟩
  · rintro ⟨t,g,c,hc,rfl⟩
    obtain ⟨a,rfl⟩ := e.surjective t
    obtain ⟨b,rfl⟩ := e.surjective g
    rw [← edgeRelabel_cycles e p] at hc
    obtain ⟨z,hz,rfl⟩ := hc
    exact ⟨translatedNorm a b n z,⟨a,b,z,hz,rfl⟩,edgeRelabel_norm e a b n z⟩

theorem edgeRelabel_power_norm_span (e : D ≃* E) (p : Words d →* D) (n : ℕ) :
    (AddSubgroup.closure (Set.range (fun z : D × Words d =>
      (trace p (z.2^n)).cost z.1) ∪ allNormCycles p n)).map
        (edgeRelabel e d).toAddMonoidHom =
      AddSubgroup.closure (Set.range (fun z : E × Words d =>
        (trace (e.toMonoidHom.comp p) (z.2^n)).cost z.1) ∪
          allNormCycles (e.toMonoidHom.comp p) n) := by
  rw [AddMonoidHom.map_closure,Set.image_union]
  change AddSubgroup.closure ((edgeRelabel e d) '' _ ∪ (edgeRelabel e d) '' _) = _
  rw [edgeRelabel_power_image,edgeRelabel_norm_image]

noncomputable def binaryGridMulEquiv (n : ℕ) [NeZero n] : Binary.A n ≃* Grid n where
  toFun := Binary.coord n
  invFun := Binary.back n
  left_inv a := Binary.recover a
  right_inv a := by
    change Multiplicative.ofAdd (Binary.xy (Binary.pos n a.toAdd.1.val a.toAdd.2.val))=a
    rw [Binary.xy_pos,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    rfl
  map_mul' := map_mul (Binary.coord n)

theorem binaryGrid_projection (n : ℕ) [NeZero n] :
    (binaryGridMulEquiv n).toMonoidHom.comp (Binary.P n) = gridProjection n := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i
  · change Multiplicative.ofAdd (Binary.xy (Binary.X n)) = gridProjection n (FreeGroup.of 0)
    rw [Binary.xy_X,gridProjection_x]
  · change Multiplicative.ofAdd (Binary.xy (Binary.Y n)) = gridProjection n (FreeGroup.of 1)
    rw [Binary.xy_Y,gridProjection_y]

theorem binary_analyticCycleLattice_map_grid (n : ℕ) [NeZero n] :
    (analyticCycleLattice n).map (edgeRelabel (binaryGridMulEquiv n) 2).toAddMonoidHom =
      (edgeBoundary (gridProjection n)).ker := by
  rw [analyticCycleLattice,edgeRelabel_cycles,binaryGrid_projection]

theorem binary_analyticRelationLattice_map_grid (n : ℕ) [NeZero n] :
    (analyticRelationLattice n).map (edgeRelabel (binaryGridMulEquiv n) 2).toAddMonoidHom =
      powerLattice n ⊔ normLattice n := by
  rw [analyticRelationLattice,← cycleRelations_eq_allNormCycles (Binary.P n)
    Binary.secW Binary.sec_proj n,cycleRelations_eq_power_norm_span (Binary.P n)
    Binary.secW Binary.sec_proj n,edgeRelabel_power_norm_span,binaryGrid_projection,
    AddSubgroup.closure_union]
  rfl

theorem gridLowerRelations_as_edges (n : ℕ) :
    (gridLowerRelations n).map (edgeBoundary (gridProjection n)).ker.subtype =
      powerLattice n ⊔ normLattice n := by
  rw [gridLowerRelations,AddSubgroup.map_sup,gridPowerCycles_as_edges,gridNormCycles_as_edges]

theorem gridLowerRelations_index_eq_analytic (n : ℕ) [NeZero n] :
    (gridLowerRelations n).index =
      (analyticRelationLattice n).relIndex (analyticCycleLattice n) := by
  have htop : (⊤ : AddSubgroup (edgeBoundary (gridProjection n)).ker).map
      (edgeBoundary (gridProjection n)).ker.subtype=(edgeBoundary (gridProjection n)).ker := by
    rw [AddSubgroup.map_top,AddSubgroup.range_subtype]
  have hi := AddSubgroup.relIndex_map_map_of_injective
    (f:=(edgeBoundary (gridProjection n)).ker.subtype)
    (gridLowerRelations n) (⊤ : AddSubgroup (edgeBoundary (gridProjection n)).ker)
    (edgeBoundary (gridProjection n)).ker.subtype_injective
  rw [gridLowerRelations_as_edges,htop,AddSubgroup.relIndex_top_right] at hi
  rw [← hi,← binary_analyticRelationLattice_map_grid,
    ← binary_analyticCycleLattice_map_grid]
  exact AddSubgroup.relIndex_map_map_of_injective
    (f:=(edgeRelabel (binaryGridMulEquiv n) 2).toAddMonoidHom) _ _
    (edgeRelabel (binaryGridMulEquiv n) 2).injective

#print axioms edgeRelabel_trace
#print axioms edgeRelabel_cycles
#print axioms edgeRelabel_norm_image
#print axioms binary_analyticRelationLattice_map_grid
#print axioms gridLowerRelations_index_eq_analytic

end BurnsideRankTwo
