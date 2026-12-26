module

public import BurnsideRankTwo.GraphPowerSpan

@[expose] public section

namespace BurnsideRankTwo
namespace GridContraction
open OMA.S_mo_485088
open scoped BigOperators

def fineRoot (p l : ℕ) (b : Grid l) : Grid (p*l) :=
  Multiplicative.ofAdd (((p*b.toAdd.1.val : ℕ) : ZMod (p*l)),
    ((p*b.toAdd.2.val : ℕ) : ZMod (p*l)))

theorem coarseVertex_fineRoot (p l : ℕ) (hp : 0<p) [NeZero l] (b : Grid l) :
    coarseVertex p l (fineRoot p l b) = b := by
  change Multiplicative.ofAdd
    (coarseCoord p l ((p*b.toAdd.1.val : ℕ) : ZMod (p*l)),
      coarseCoord p l ((p*b.toAdd.2.val : ℕ) : ZMod (p*l))) = b
  rw [coarseCoord_natCast p l _ hp,coarseCoord_natCast p l _ hp,
    Nat.mul_div_cancel_left _ hp,Nat.mul_div_cancel_left _ hp,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  rfl

theorem scaled_value (p l a : ℕ) :
    ((p*(a%l) : ℕ) : ZMod (p*l)) = (p*a : ℕ) := by
  have he : p*(a%l) + (p*l)*(a/l) = p*a := by
    calc
      _ = p*(a%l+l*(a/l)) := by ring
      _ = _ := by rw [Nat.mod_add_div]
  have h := congrArg (fun x : ℕ => (x : ZMod (p*l))) he
  rw [Nat.cast_add, Nat.cast_mul (p*l) (a/l), ZMod.natCast_self, zero_mul, add_zero] at h
  exact h

theorem fineRoot_step_x (p l : ℕ) (b : Grid l) (j : ℕ) :
    fineRoot p l b*(gridProjection (p*l) (FreeGroup.of (0 : Fin 2)))^j =
      Multiplicative.ofAdd (((p*b.toAdd.1.val+j : ℕ) : ZMod (p*l)),
        ((p*b.toAdd.2.val : ℕ) : ZMod (p*l))) := by
  rw [gridProjection_x]
  change Multiplicative.ofAdd
    (((p*b.toAdd.1.val : ℕ) : ZMod (p*l)) + j • (1 : ZMod (p*l)),
     ((p*b.toAdd.2.val : ℕ) : ZMod (p*l)) + j • (0 : ZMod (p*l))) = _
  simp [nsmul_eq_mul,Nat.cast_add]

theorem fineRoot_step_y (p l : ℕ) (b : Grid l) (j : ℕ) :
    fineRoot p l b*(gridProjection (p*l) (FreeGroup.of (1 : Fin 2)))^j =
      Multiplicative.ofAdd (((p*b.toAdd.1.val : ℕ) : ZMod (p*l)),
        ((p*b.toAdd.2.val+j : ℕ) : ZMod (p*l))) := by
  rw [gridProjection_y]
  change Multiplicative.ofAdd
    (((p*b.toAdd.1.val : ℕ) : ZMod (p*l)) + j • (0 : ZMod (p*l)),
     ((p*b.toAdd.2.val : ℕ) : ZMod (p*l)) + j • (1 : ZMod (p*l))) = _
  simp [nsmul_eq_mul,Nat.cast_add]

theorem fineRoot_step_endpoint (p l : ℕ) [NeZero l] (b : Grid l) (i : Fin 2) :
    fineRoot p l b*(gridProjection (p*l) (FreeGroup.of i))^p =
      fineRoot p l (b*gridProjection l (FreeGroup.of i)) := by
  have hscale (x : ZMod l) : ((p*(x+1).val : ℕ) : ZMod (p*l)) = (p*x.val+p : ℕ) := by
    calc
      _ = ((p*((x.val : ZMod l)+1).val : ℕ) : ZMod (p*l)) := by rw [ZMod.natCast_zmod_val]
      _ = _ := by rw [← Nat.cast_one,← Nat.cast_add,ZMod.val_natCast,scaled_value,Nat.mul_add,Nat.mul_one]
  have hi : i=0 ∨ i=1 := by
    by_cases h : i=0
    · exact Or.inl h
    · right
      have hv : i.val ≠ 0 := fun hv => h (Fin.ext hv)
      apply Fin.ext
      omega
  rcases hi with rfl|rfl
  · rw [fineRoot_step_x,gridProjection_x]
    change Multiplicative.ofAdd (((p*b.toAdd.1.val+p : ℕ) : ZMod (p*l)),
        ((p*b.toAdd.2.val : ℕ) : ZMod (p*l))) =
      Multiplicative.ofAdd (((p*(b.toAdd.1+1).val : ℕ) : ZMod (p*l)),
        ((p*(b.toAdd.2+0).val : ℕ) : ZMod (p*l)))
    rw [add_zero,hscale]
  · rw [fineRoot_step_y,gridProjection_y]
    change Multiplicative.ofAdd (((p*b.toAdd.1.val : ℕ) : ZMod (p*l)),
        ((p*b.toAdd.2.val+p : ℕ) : ZMod (p*l))) =
      Multiplicative.ofAdd (((p*(b.toAdd.1+0).val : ℕ) : ZMod (p*l)),
        ((p*(b.toAdd.2+1).val : ℕ) : ZMod (p*l)))
    rw [add_zero,hscale]

theorem fineRoot_inner_step (p l : ℕ) (hp : 0<p) [NeZero l]
    (b : Grid l) (i : Fin 2) (j : ℕ) (hj : j<p) :
    coarseVertex p l (fineRoot p l b*(gridProjection (p*l) (FreeGroup.of i))^j) = b ∧
    edgeLabel p l (fineRoot p l b*(gridProjection (p*l) (FreeGroup.of i))^j) i =
      if j+1=p then FreeGroup.of i else 1 := by
  have hi : i=0 ∨ i=1 := by
    by_cases h : i=0
    · exact Or.inl h
    · right
      have hv : i.val ≠ 0 := fun hv => h (Fin.ext hv)
      apply Fin.ext
      omega
  rcases hi with rfl|rfl
  · rw [fineRoot_step_x]
    constructor
    · change Multiplicative.ofAdd
        (coarseCoord p l ((p*b.toAdd.1.val+j : ℕ) : ZMod (p*l)),
          coarseCoord p l ((p*b.toAdd.2.val : ℕ) : ZMod (p*l))) = b
      rw [coarseCoord_natCast p l _ hp,coarseCoord_natCast p l _ hp,
        Nat.add_comm (p*b.toAdd.1.val) j,Nat.add_mul_div_left _ _ hp,
        Nat.div_eq_of_lt hj,zero_add,Nat.mul_div_cancel_left _ hp,
        ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
      rfl
    · simp only [edgeLabel, if_pos rfl,ite_true]
      change (if residueVal p l ((p*b.toAdd.1.val+j : ℕ) : ZMod (p*l))+1=p then _ else _) = _
      rw [residue_natCast,Nat.add_mod]
      simp [Nat.mod_eq_of_lt hj]
  · rw [fineRoot_step_y]
    constructor
    · change Multiplicative.ofAdd
        (coarseCoord p l ((p*b.toAdd.1.val : ℕ) : ZMod (p*l)),
          coarseCoord p l ((p*b.toAdd.2.val+j : ℕ) : ZMod (p*l))) = b
      rw [coarseCoord_natCast p l _ hp,coarseCoord_natCast p l _ hp,
        Nat.add_comm (p*b.toAdd.2.val) j,Nat.add_mul_div_left _ _ hp,
        Nat.div_eq_of_lt hj,zero_add,Nat.mul_div_cancel_left _ hp,
        ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
      rfl
    · simp only [edgeLabel, if_neg (by decide : (1 : Fin 2) ≠ 0)]
      change (if residueVal p l ((p*b.toAdd.2.val+j : ℕ) : ZMod (p*l))+1=p then _ else _) = _
      rw [residue_natCast,Nat.add_mod]
      simp [Nat.mod_eq_of_lt hj]

def liftGridEdges (p l : ℕ) : Edges (Grid l) 2 →+ Edges (Grid (p*l)) 2 :=
  FreeAbelianGroup.lift fun z =>
    (trace (gridProjection (p*l)) ((FreeGroup.of z.2)^p)).cost (fineRoot p l z.1)

def liftGridVertices (p l : ℕ) :
    FreeAbelianGroup (Grid l) →+ FreeAbelianGroup (Grid (p*l)) :=
  FreeAbelianGroup.map (fineRoot p l)

theorem liftGridEdges_boundary (p l : ℕ) [NeZero l] (z : Edges (Grid l) 2) :
    edgeBoundary (gridProjection (p*l)) (liftGridEdges p l z) =
      liftGridVertices p l (edgeBoundary (gridProjection l) z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of z =>
    obtain ⟨b,i⟩ := z
    rw [liftGridEdges,FreeAbelianGroup.lift_apply_of]
    change C (gridProjection (p*l)) (edgeBoundary (gridProjection (p*l)))
      (fineRoot p l b) ((FreeGroup.of i)^p) = _
    rw [trace_boundary,map_pow,fineRoot_step_endpoint,edgeBoundary,
      FreeAbelianGroup.lift_apply_of,map_sub,liftGridVertices,
      FreeAbelianGroup.map_of_apply,FreeAbelianGroup.map_of_apply]
  | neg z hz => simp only [map_neg,hz]
  | add z t hz ht => simp only [map_add,hz,ht]

theorem gridContract_liftEdges (p l : ℕ) (hp : 0<p) [NeZero l]
    (z : Edges (Grid l) 2) :
    gridContract p l (liftGridEdges p l z) = z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of z =>
    obtain ⟨b,i⟩ := z
    rw [liftGridEdges,FreeAbelianGroup.lift_apply_of]
    change C (gridProjection (p*l)) (gridContract p l) (fineRoot p l b)
      ((FreeGroup.of i)^p) = FreeAbelianGroup.of (b,i)
    rw [cpow]
    simp only [cgen]
    rw [Finset.sum_eq_single (p-1)]
    · have hlt : p-1<p := by omega
      obtain ⟨hcoarse,hlabel⟩ := fineRoot_inner_step p l hp b i (p-1) hlt
      have hlast : p-1+1=p := by omega
      rw [if_pos hlast] at hlabel
      rw [gridContract,contractEdges,FreeAbelianGroup.lift_apply_of,hcoarse,hlabel]
      change C (gridProjection l) (AddMonoidHom.id _) b (FreeGroup.of i) = _
      rw [cgen,AddMonoidHom.id_apply]
    · intro j hj hne
      have hlt := Finset.mem_range.mp hj
      obtain ⟨hcoarse,hlabel⟩ := fineRoot_inner_step p l hp b i j hlt
      have hn : j+1≠p := by omega
      rw [if_neg hn] at hlabel
      rw [gridContract,contractEdges,FreeAbelianGroup.lift_apply_of,hlabel,map_one]
      rfl
    · simp [show p-1<p by omega]
  | neg z hz => simp only [map_neg,hz]
  | add z t hz ht => simp only [map_add,hz,ht]

theorem cycles_contract_surjective (p l : ℕ) (hp : 1<p)
    [NeZero (p*l)] [NeZero l] :
    ((edgeBoundary (gridProjection (p*l))).ker).map (gridContract p l) =
      (edgeBoundary (gridProjection l)).ker := by
  apply le_antisymm
  · exact contract_cycles (gridProjection (p*l)) (gridProjection l)
      (coarseVertex p l) (edgeLabel p l) (edgeLabel_endpoint p l hp)
  · intro z hz
    refine ⟨liftGridEdges p l z,?_,gridContract_liftEdges p l (by omega) z⟩
    change edgeBoundary (gridProjection (p*l)) (liftGridEdges p l z) = 0
    rw [liftGridEdges_boundary,show edgeBoundary (gridProjection l) z=0 from hz,map_zero]

end GridContraction
end BurnsideRankTwo
