module

public import BurnsideRankTwo.SignedActualGraphTop
public import BurnsideRankTwo.ScalarTopWrapper

@[expose] public section

namespace BurnsideRankTwo
open OMA.S_mo_485088

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem image_relative_index_eq_sup_kernel {E F : Type*}
    [AddCommGroup E] [AddCommGroup F] (f : E →+ F) (S : AddSubgroup E) :
    (S.map f).relIndex f.range = (S ⊔ f.ker).index := by
  rw [← AddSubgroup.map_top, ← AddSubgroup.relIndex_comap (S.map f) f ⊤,
    AddSubgroup.comap_map_eq, AddSubgroup.relIndex_top_right]

theorem signed_graph_top_factor (p k : ℕ) [Fact p.Prime] :
    ∃ t g : ℕ,
      ((analyticRelationLattice (p^(k+2))).map
        (signedPairGraphProjection p (k+1))).relIndex
          ((analyticCycleLattice (p^(k+2))).map
            (signedPairGraphProjection p (k+1))) = p^g ∧
      2*t + (p+1)*(p^(k+1))^2 =
        (k+2)*((p^(k+1))^2*(p^2-1)) + 2*(p^(k+1))^2 ∧
      g+(p+1)*p^(k+1)=t+2 := by
  obtain ⟨t,ht,hex⟩ := scalarTop_index p (k+1)
  have hs :
      ((directionSum (directionLine (R := ZMod (p^((k+1)+1))))).map
        (signedScalarQProjection p (k+1))).relIndex
          (signedScalarQProjection p (k+1)).range = p^t := by
    rw [image_relative_index_eq_sup_kernel,signedScalarQProjection_ker]
    exact ht
  have top := signedActualGraphTopExponent p (k+1) t hs
  let P := (p+1)*p^(k+1)
  have hp2 : 2 ≤ P := by
    dsimp [P]
    have hp : p.Prime := Fact.out
    calc
      2 ≤ p+1 := hp.two_le.trans (Nat.le_succ p)
      _ = (p+1)*1 := by simp
      _ ≤ (p+1)*p^(k+1) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (pow_pos hp.pos _))
  refine ⟨t,t-(P-2),?_,?_,?_⟩
  · simpa only [Nat.add_assoc] using top.2
  · simpa only [Nat.add_assoc] using hex
  · have hle : P-2 ≤ t := top.1
    omega

#print axioms image_relative_index_eq_sup_kernel
#print axioms signed_graph_top_factor
end BurnsideRankTwo
