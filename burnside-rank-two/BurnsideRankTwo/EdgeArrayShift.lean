module

public import BurnsideRankTwo.EdgeArrayEquiv

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088
open scoped BigOperators

def shiftArrayPair {T : Type*} [Add T] (t : T) : ((T → ℤ) × (T → ℤ)) →+ ((T → ℤ) × (T → ℤ)) where
  toFun f := (fun v => f.1 (v+t),fun v => f.2 (v+t))
  map_zero' := rfl
  map_add' f g := rfl

theorem pointDelta_shift {T : Type} [AddCommGroup T] (a t : T) :
    (fun v => intPointDelta a (v+t)) = intPointDelta (a-t) := by
  classical
  funext v
  have he : v+t=a ↔ v=a-t := eq_sub_iff_add_eq.symm
  simp [intPointDelta,he]

theorem negGrid_mul (n : ℕ) [NeZero n] (t a : Binary.A n) :
    binaryNegGrid n (t*a) = binaryNegGrid n a-Binary.xy t := by
  change -Binary.xy (t*a) = -Binary.xy a-Binary.xy t
  rw [Binary.xy_mul]
  abel

theorem binaryEdgeArray_shift (n : ℕ) [NeZero n] (t : Binary.A n)
    (e : Edges (Binary.A n) 2) :
    binaryEdgeArray n (shiftEdges t e) = shiftArrayPair (Binary.xy t) (binaryEdgeArray n e) := by
  induction e using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg z hz => rw [map_neg,map_neg,map_neg,map_neg,hz]
  | add z w hz hw => rw [map_add,map_add,map_add,map_add,hz,hw]
  | of z =>
    obtain ⟨a,i⟩ := z
    fin_cases i
    · rw [shiftEdges,FreeAbelianGroup.lift_apply_of]
      change binaryEdgeArray n (FreeAbelianGroup.of (t*a,0)) = _
      change _ = shiftArrayPair (Binary.xy t) (binaryEdgeArray n (FreeAbelianGroup.of (a,0)))
      rw [binaryEdgeArray_basis_x,binaryEdgeArray_basis_x]
      change (intPointDelta (binaryNegGrid n (t*a)),0) =
        ((fun v => intPointDelta (binaryNegGrid n a) (v+Binary.xy t)),0)
      rw [pointDelta_shift,negGrid_mul]
    · rw [shiftEdges,FreeAbelianGroup.lift_apply_of]
      change binaryEdgeArray n (FreeAbelianGroup.of (t*a,1)) = _
      change _ = shiftArrayPair (Binary.xy t) (binaryEdgeArray n (FreeAbelianGroup.of (a,1)))
      rw [binaryEdgeArray_basis_y,binaryEdgeArray_basis_y]
      change (0,intPointDelta (binaryNegGrid n (t*a))) =
        (0,(fun v => intPointDelta (binaryNegGrid n a) (v+Binary.xy t)))
      rw [pointDelta_shift,negGrid_mul]

theorem edge_array_xy_pow (n j : ℕ) (g : Binary.A n) : Binary.xy (g^j) = j • Binary.xy g := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ,Binary.xy_mul,ih,succ_nsmul]

theorem translatedNorm_apply_sum {D : Type} [Group D] {d : ℕ}
    (t g : D) (n : ℕ) (e : Edges D d) :
    translatedNorm t g n e = ∑ j ∈ Finset.range n, shiftEdges (t*g^j) e := by
  induction n with
  | zero => simp [translatedNorm]
  | succ n ih =>
    unfold translatedNorm at ih ⊢
    simp only [Finset.sum_range_succ,AddMonoidHom.add_apply,ih]

theorem binaryEdgeArray_translatedNorm (n : ℕ) [NeZero n] (t g : Binary.A n)
    (e : Edges (Binary.A n) 2) :
    binaryEdgeArray n (translatedNorm t g n e) =
      ∑ j ∈ Finset.range n, shiftArrayPair (Binary.xy t + j • Binary.xy g) (binaryEdgeArray n e) := by
  rw [translatedNorm_apply_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [binaryEdgeArray_shift,Binary.xy_mul,edge_array_xy_pow]

theorem trace_power_eq_translatedNorm {D : Type} [Group D] {d : ℕ}
    (P : Words d →* D) (t : D) (w : Words d) (n : ℕ) :
    (trace P (w^n)).cost t = translatedNorm t (P w) n ((trace P w).cost 1) := by
  change C P (AddMonoidHom.id _) t (w^n) = _
  rw [cpow,translatedNorm_apply_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [shift_trace,mul_one]
  rfl

#print axioms binaryEdgeArray_translatedNorm
#print axioms trace_power_eq_translatedNorm

end BurnsideRankTwo
