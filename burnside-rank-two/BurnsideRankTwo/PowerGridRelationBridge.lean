module

public import BurnsideRankTwo.PowerGridModulusBridge

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088 GridContraction ChainCoordinates
open scoped BigOperators

variable {Q D E : Type} [Group Q] [Group D] [Group E] {d : ℕ}

def inducedNormCycles (h : Q →* D) (p : Words d →* D) (n : ℕ) :
    Set (Edges D d) :=
  {e | ∃ t g : Q, ∃ c : Edges D d, c ∈ (edgeBoundary p).ker ∧
    e = translatedNorm (h t) (h g) n c}

theorem subtype_cyclicNorm_along (h : Q →* D) (p : Words d →* D)
    (n : ℕ) (t g : Q) (x : (edgeBoundary p).ker) :
    (CoefficientNorm.cyclicNorm (fun a => shiftCycle p (h a)) n t g x).val =
      translatedNorm (h t) (h g) n x.val := by
  change (edgeBoundary p).ker.subtype
    (CoefficientNorm.cyclicNorm (fun a => shiftCycle p (h a)) n t g x)=_
  rw [CoefficientNorm.cyclicNorm_apply,map_sum,translatedNorm_sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  change shiftEdges (h (t*g^j)) x.val=_
  rw [map_mul,map_pow]

theorem inducedNormCycleLattice_as_edges (h : Q →* D) (p : Words d →* D) (n : ℕ) :
    (CoefficientNorm.normLattice (fun a => shiftCycle p (h a)) n).map
      (edgeBoundary p).ker.subtype = AddSubgroup.closure (inducedNormCycles h p n) := by
  apply le_antisymm
  · rw [AddSubgroup.map_le_iff_le_comap,CoefficientNorm.normLattice,AddSubgroup.closure_le]
    rintro _ ⟨t,g,x,rfl⟩
    change (CoefficientNorm.cyclicNorm (fun a => shiftCycle p (h a)) n t g x).val ∈
      AddSubgroup.closure (inducedNormCycles h p n)
    rw [subtype_cyclicNorm_along]
    exact AddSubgroup.subset_closure ⟨t,g,x.val,x.property,rfl⟩
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨t,g,x,hx,rfl⟩
    let y : (edgeBoundary p).ker := ⟨x,hx⟩
    refine ⟨CoefficientNorm.cyclicNorm (fun a => shiftCycle p (h a)) n t g y,
      AddSubgroup.subset_closure ⟨t,g,y,rfl⟩,?_⟩
    exact subtype_cyclicNorm_along h p n t g y

theorem edgeRelabel_induced_norm_image (e : D ≃* E) (h : Q →* D)
    (p : Words d →* D) (n : ℕ) :
    (edgeRelabel e d) '' inducedNormCycles h p n =
      inducedNormCycles (e.toMonoidHom.comp h) (e.toMonoidHom.comp p) n := by
  ext y
  constructor
  · rintro ⟨_,⟨t,g,c,hc,rfl⟩,rfl⟩
    have hh : edgeRelabel e d c ∈ (edgeBoundary (e.toMonoidHom.comp p)).ker := by
      rw [← edgeRelabel_cycles e p]
      exact ⟨c,hc,rfl⟩
    exact ⟨t,g,edgeRelabel e d c,hh,edgeRelabel_norm e (h t) (h g) n c⟩
  · rintro ⟨t,g,c,hc,rfl⟩
    rw [← edgeRelabel_cycles e p] at hc
    obtain ⟨z,hz,rfl⟩ := hc
    exact ⟨translatedNorm (h t) (h g) n z,⟨t,g,z,hz,rfl⟩,edgeRelabel_norm e (h t) (h g) n z⟩

theorem fineInducedRelations_as_edges (p l : ℕ) [NeZero l] :
    (fineInducedRelations p l).map (edgeBoundary (gridProjection (p*l))).ker.subtype =
      AddSubgroup.closure (Set.range (fun z : Grid (p*l) × Words 2 =>
        (trace (gridProjection (p*l)) (z.2^(p*l))).cost z.1) ∪
          inducedNormCycles (scaleEmbed p l) (gridProjection (p*l)) l) := by
  rw [fineInducedRelations,AddSubgroup.map_sup,gridPowerCycles_as_edges]
  unfold fineCycleAction
  rw [inducedNormCycleLattice_as_edges,powerLattice,AddSubgroup.closure_union]

def gridMulCast {m n : ℕ} (h : m=n) : Grid m ≃* Grid n := by
  subst n
  exact MulEquiv.refl _

theorem gridMulCast_projection {m n : ℕ} (h : m=n) :
    (gridMulCast h).toMonoidHom.comp (gridProjection m)=gridProjection n := by
  subst n
  rfl

theorem gridMulCast_toAdd {m n : ℕ} (h : m=n) (g : Grid m) :
    (gridMulCast h g).toAdd=castGridPlane h g.toAdd := by
  subst n
  rfl

theorem edgeRelabel_refl {G : Type} [Group G] (d : ℕ) (z : Edges G d) :
    edgeRelabel (MulEquiv.refl G) d z=z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of a => rcases a with ⟨a,i⟩; rw [edgeRelabel_of] <;> rfl
  | neg x hx => rw [map_neg,hx]
  | add x y hx hy => rw [map_add,hx,hy]

theorem edgeRelabel_trans {F : Type} [Group F]
    (e : D ≃* E) (f : E ≃* F) (z : Edges D d) :
    edgeRelabel (e.trans f) d z=edgeRelabel f d (edgeRelabel e d z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of a => rcases a with ⟨a,i⟩; rw [edgeRelabel_of,edgeRelabel_of,edgeRelabel_of] <;> rfl
  | neg x hx => rw [map_neg,map_neg,map_neg,hx]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

theorem gridCycleCast_val {m n : ℕ} (h : m=n)
    (z : (edgeBoundary (gridProjection m)).ker) :
    (gridCycleCast h z).val=edgeRelabel (gridMulCast h) 2 z.val := by
  subst n
  change z.val=edgeRelabel (MulEquiv.refl _) 2 z.val
  rw [edgeRelabel_refl]

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

noncomputable def binaryGridProductEquiv (p k : ℕ) [Fact p.Prime] :
    Binary.A (p^(k+1)) ≃* Grid (p*p^k) :=
  (binaryGridMulEquiv (p^(k+1))).trans (gridMulCast (pow_succ' p k))

theorem binaryGridProduct_projection (p k : ℕ) [Fact p.Prime] :
    (binaryGridProductEquiv p k).toMonoidHom.comp (Binary.P (p^(k+1))) =
      gridProjection (p*p^k) := by
  change (gridMulCast (pow_succ' p k)).toMonoidHom.comp
    ((binaryGridMulEquiv (p^(k+1))).toMonoidHom.comp (Binary.P (p^(k+1))))=_
  rw [binaryGrid_projection,gridMulCast_projection]

theorem binaryGridProduct_cycle_val (p k : ℕ) [Fact p.Prime]
    (e : Edges (Binary.A (p^(k+1))) 2) (he : e ∈ analyticCycleLattice (p^(k+1))) :
    (gridCycleCast (pow_succ' p k) (binaryToGridCycle (p^(k+1)) e he)).val =
      edgeRelabel (binaryGridProductEquiv p k) 2 e := by
  rw [gridCycleCast_val]
  exact (edgeRelabel_trans (binaryGridMulEquiv (p^(k+1))) (gridMulCast (pow_succ' p k)) e).symm

noncomputable def binaryInducedEmbed (p k : ℕ) [Fact p.Prime] :
    Grid (p^k) →* Binary.A (p^(k+1)) :=
  (binaryGridProductEquiv p k).symm.toMonoidHom.comp (scaleEmbed p (p^k))

theorem binaryGridProduct_embed (p k : ℕ) [Fact p.Prime] (t : Grid (p^k)) :
    binaryGridProductEquiv p k (binaryInducedEmbed p k t)=scaleEmbed p (p^k) t :=
  (binaryGridProductEquiv p k).apply_symm_apply _

theorem binaryInducedEmbed_xy (p k : ℕ) [Fact p.Prime] (t : Grid (p^k)) :
    Binary.xy (binaryInducedEmbed p k t)=inflateNormPlane p k Fact.out t.toAdd := by
  apply (castGridPlane (pow_succ' p k)).injective
  rw [cast_inflateNormPlane_eq_scaleEmbed]
  have h := congrArg Multiplicative.toAdd (binaryGridProduct_embed p k t)
  change (gridMulCast (pow_succ' p k)
    (binaryGridMulEquiv (p^(k+1)) (binaryInducedEmbed p k t))).toAdd=_ at h
  rw [gridMulCast_toAdd] at h
  exact h

theorem binary_induced_relation_decomposition (p k : ℕ) [Fact p.Prime]
    (e : Edges (Binary.A (p^(k+1))) 2) (he : e ∈ analyticCycleLattice (p^(k+1)))
    (hr : gridCycleCast (pow_succ' p k) (binaryToGridCycle (p^(k+1)) e he) ∈
      fineInducedRelations p (p^k)) :
    e ∈ AddSubgroup.closure (Set.range (fun z : Binary.A (p^(k+1)) × Words 2 =>
      (trace (Binary.P (p^(k+1))) (z.2^(p^(k+1)))).cost z.1) ∪
        inducedNormCycles (binaryInducedEmbed p k) (Binary.P (p^(k+1))) (p^k)) := by
  let B := AddSubgroup.closure (Set.range (fun z : Binary.A (p^(k+1)) × Words 2 =>
      (trace (Binary.P (p^(k+1))) (z.2^(p^(k+1)))).cost z.1) ∪
        inducedNormCycles (binaryInducedEmbed p k) (Binary.P (p^(k+1))) (p^k))
  let E := binaryGridProductEquiv p k
  have hcomp : E.toMonoidHom.comp (binaryInducedEmbed p k)=scaleEmbed p (p^k) := by
    apply MonoidHom.ext
    intro t
    exact binaryGridProduct_embed p k t
  have hm : B.map (edgeRelabel E 2).toAddMonoidHom =
      (fineInducedRelations p (p^k)).map (edgeBoundary (gridProjection (p*p^k))).ker.subtype := by
    unfold B E
    rw [AddMonoidHom.map_closure,Set.image_union]
    change AddSubgroup.closure ((edgeRelabel (binaryGridProductEquiv p k) 2) '' _ ∪
      (edgeRelabel (binaryGridProductEquiv p k) 2) '' _) = _
    rw [edgeRelabel_power_image,edgeRelabel_induced_norm_image,binaryGridProduct_projection,
      hcomp,fineInducedRelations_as_edges]
    simp only [pow_succ' p k]
  have hh : edgeRelabel E 2 e ∈ B.map (edgeRelabel E 2).toAddMonoidHom := by
    rw [hm]
    exact ⟨_,hr,binaryGridProduct_cycle_val p k e he⟩
  obtain ⟨x,hx,hxe⟩ := hh
  exact ((edgeRelabel E 2).injective hxe) ▸ hx

#print axioms fineInducedRelations_as_edges
#print axioms binaryInducedEmbed_xy
#print axioms binary_induced_relation_decomposition

end BurnsideRankTwo
