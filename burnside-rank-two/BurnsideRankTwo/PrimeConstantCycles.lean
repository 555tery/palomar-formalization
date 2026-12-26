module

public import BurnsideRankTwo.PrimeEdgeArrayTransport

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088
open scoped BigOperators

theorem analyticWordPower_mem (n : ℕ) [NeZero n] (t : Binary.A n) (w : Words 2) :
    (trace (Binary.P n) (w^n)).cost t ∈ analyticRelationLattice n := by
  let U := AddSubgroup.closure (rows (Binary.P n) Binary.secW n)
  let q := QuotientAddGroup.mk' U
  have hU : U ≤ q.ker := by change U ≤ (QuotientAddGroup.mk' U).ker; rw [QuotientAddGroup.ker_mk']
  have h := (test (Binary.P n) Binary.secW Binary.sec_proj q n).mp hU
  have hz : q ((trace (Binary.P n) (w^n)).cost t) = 0 := h.2 t w
  have hmem : (trace (Binary.P n) (w^n)).cost t ∈ U :=
    (QuotientAddGroup.eq_zero_iff _).mp hz
  have hcycle : (trace (Binary.P n) (w^n)).cost t ∈ analyticCycleLattice n :=
    power_boundary (Binary.P n) n Binary.torsion t w
  rw [analyticRelationLattice, ← cycleRelations_eq_allNormCycles
      (Binary.P n) Binary.secW Binary.sec_proj n]
  rw [← actual_cycle_relations (Binary.P n) Binary.secW Binary.sec_proj Binary.sec_one n Binary.torsion]
  exact ⟨hmem,hcycle⟩

theorem trace_generator_power (n : ℕ) [NeZero n] (a : Binary.A n) (i : Fin 2) :
    (trace (Binary.P n) ((FreeGroup.of i)^n)).cost a =
      ∑ j ∈ Finset.range n, FreeAbelianGroup.of (a*(Binary.P n (FreeGroup.of i))^j,i) := by
  change C (Binary.P n) (AddMonoidHom.id _) a ((FreeGroup.of i)^n) = _
  rw [cpow]
  apply Finset.sum_congr rfl
  intro j _
  rw [cgen]
  rfl

variable (p : ℕ) [Fact p.Prime]

noncomputable def axisTotalX : Edges (Binary.A p) 2 :=
  ∑ b : ZMod p, (trace (Binary.P p) (Binary.x^p)).cost (Binary.pos p 0 b.val)

noncomputable def axisTotalY : Edges (Binary.A p) 2 :=
  ∑ b : ZMod p, (trace (Binary.P p) (Binary.y^p)).cost (Binary.pos p b.val 0)

theorem axisTotalX_mem : axisTotalX p ∈ analyticRelationLattice p :=
  AddSubgroup.sum_mem _ (fun b _ => analyticWordPower_mem p _ _)

theorem axisTotalY_mem : axisTotalY p ∈ analyticRelationLattice p :=
  AddSubgroup.sum_mem _ (fun b _ => analyticWordPower_mem p _ _)

theorem grid_axis_x (b : ZMod p) (j : ℕ) :
    binaryNegGrid p (Binary.pos p 0 b.val * Binary.X p ^ j) = (-(j : ZMod p),-b) := by
  have h : Binary.pos p 0 b.val * Binary.X p ^ j = Binary.pos p j b.val := by
    simp [Binary.pos,mul_comm]
  rw [h]
  change -Binary.xy (Binary.pos p j b.val)=_
  rw [Binary.xy_pos,ZMod.natCast_zmod_val]
  rfl

theorem grid_axis_y (b : ZMod p) (j : ℕ) :
    binaryNegGrid p (Binary.pos p b.val 0 * Binary.Y p ^ j) = (-b,-(j : ZMod p)) := by
  have h : Binary.pos p b.val 0 * Binary.Y p ^ j = Binary.pos p b.val j := by
    simp [Binary.pos]
  rw [h]
  change -Binary.xy (Binary.pos p b.val j)=_
  rw [Binary.xy_pos,ZMod.natCast_zmod_val]
  rfl

theorem delta_square_sum_x (v : ZMod p × ZMod p) :
    (∑ b : ZMod p, ∑ j ∈ Finset.range p, primePointDelta p (-(j : ZMod p),-b) v) = 1 := by
  classical
  rw [Finset.sum_eq_single (-v.2)]
  · rw [Finset.sum_eq_single (-v.1).val]
    · simp [primePointDelta,ZMod.natCast_zmod_val]
    · intro j hj hne
      apply if_neg
      intro he
      have hh := congrArg Prod.fst he
      have hj' : j < p := Finset.mem_range.mp hj
      have hc : (j : ZMod p) = -v.1 := by simpa using congrArg Neg.neg hh.symm
      exact hne ((ZMod.val_natCast_of_lt hj').symm.trans (congrArg ZMod.val hc))
    · intro hn
      exact (hn (Finset.mem_range.mpr (ZMod.val_lt _))).elim
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro j _
    apply if_neg
    intro he
    have hh := congrArg Prod.snd he
    exact hb (by simpa using congrArg Neg.neg hh.symm)
  · simp

theorem delta_square_sum_y (v : ZMod p × ZMod p) :
    (∑ b : ZMod p, ∑ j ∈ Finset.range p, primePointDelta p (-b,-(j : ZMod p)) v) = 1 := by
  simpa [primePointDelta,Prod.ext_iff,and_comm] using delta_square_sum_x p (v.2,v.1)

theorem axisTotalX_array : binaryEdgeArray p (axisTotalX p) = (1,0) := by
  unfold axisTotalX
  rw [map_sum]
  simp_rw [Binary.x,trace_generator_power,map_sum,binaryEdgeArray_of_x]
  apply Prod.ext
  · funext v
    simp only [Prod.fst_sum,Finset.sum_apply,Prod.fst_mk,Pi.one_apply]
    simp_rw [grid_axis_x]
    exact delta_square_sum_x p v
  · funext v
    simp

theorem axisTotalY_array : binaryEdgeArray p (axisTotalY p) = (0,1) := by
  unfold axisTotalY
  rw [map_sum]
  simp_rw [Binary.y,trace_generator_power,map_sum,binaryEdgeArray_of_y]
  apply Prod.ext
  · funext v
    simp
  · funext v
    simp only [Prod.snd_sum,Finset.sum_apply,Prod.snd_mk,Pi.one_apply]
    simp_rw [grid_axis_y]
    exact delta_square_sum_y p v

theorem prime_constant_array_relations (u v : ℤ) :
    (fun _ : ZMod p × ZMod p => u,fun _ : ZMod p × ZMod p => v) ∈
      (analyticRelationLattice p).map (binaryEdgeArray p).toAddMonoidHom := by
  refine ⟨u • axisTotalX p + v • axisTotalY p,
    (analyticRelationLattice p).add_mem
      ((analyticRelationLattice p).zsmul_mem (axisTotalX_mem p) u)
      ((analyticRelationLattice p).zsmul_mem (axisTotalY_mem p) v),?_⟩
  rw [map_add,map_zsmul,map_zsmul,axisTotalX_array,axisTotalY_array]
  apply Prod.ext <;> funext x <;> simp [Pi.smul_apply,zsmul_eq_mul]

#print axioms analyticWordPower_mem
#print axioms prime_constant_array_relations

end BurnsideRankTwo
