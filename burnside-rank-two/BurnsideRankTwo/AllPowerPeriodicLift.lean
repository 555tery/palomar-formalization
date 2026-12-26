module

public import BurnsideRankTwo.NonprimitivePower
public import BurnsideRankTwo.PrimitiveFactorization
public import BurnsideRankTwo.InducedLiftClosure

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem primitive_word_factorization (p k : ℕ) [Fact p.Prime]
    (w : Words 2) :
    ∃ u : Words 2, ∃ r : ℕ,
      (IsUnit (Binary.xy (Binary.P (p^(k+1)) u)).1 ∨
        IsUnit (Binary.xy (Binary.P (p^(k+1)) u)).2) ∧
      Binary.P (p^(k+1)) w = Binary.P (p^(k+1)) (u^r) := by
  obtain ⟨g,r,hg,hr⟩ := primitive_factorization p k (Binary.xy (Binary.P (p^(k+1)) w))
  let e := Binary.grid (p^(k+1))
  let u := Binary.secW (e.symm g)
  have hcoord : Binary.xy (Binary.P (p^(k+1)) u) = g := by
    dsimp only [u]
    rw [Binary.sec_proj]
    exact e.apply_symm_apply g
  refine ⟨u,r,?_,?_⟩
  · rw [hcoord]
    exact hg
  · apply e.injective
    change Binary.xy (Binary.P (p^(k+1)) w) =
      Binary.xy (Binary.P (p^(k+1)) (u^r))
    rw [map_pow]
    have hpw : Binary.xy ((Binary.P (p^(k+1)) u)^r) =
        r • Binary.xy (Binary.P (p^(k+1)) u) := by simp [Binary.xy]
    rw [hpw,hcoord]
    exact hr

theorem all_power_pullback_of_primitive_and_norm (p k : ℕ) [Fact p.Prime]
    (hprimitive : ∀ (b : Binary.A (p^(k+1))) (u : Words 2),
      (IsUnit (Binary.xy (Binary.P (p^(k+1)) u)).1 ∨
        IsUnit (Binary.xy (Binary.P (p^(k+1)) u)).2) →
      gridEdgePullback (reducePlane p (k+1))
        (binaryEdgeArray (p^(k+1)) ((trace (Binary.P (p^(k+1))) (u^(p^(k+1)))).cost b)) ∈
        gridRelationLattice (p^(k+2)))
    (hnorm : ∀ (b g : Binary.A (p^(k+1))) (c : Edges (Binary.A (p^(k+1))) 2),
      c ∈ analyticCycleLattice (p^(k+1)) →
      gridEdgePullback (reducePlane p (k+1))
        (binaryEdgeArray (p^(k+1)) (translatedNorm b g (p^(k+1)) c)) ∈
        gridRelationLattice (p^(k+2)))
    (b : Binary.A (p^(k+1))) (w : Words 2) :
      gridEdgePullback (reducePlane p (k+1))
        (binaryEdgeArray (p^(k+1)) ((trace (Binary.P (p^(k+1))) (w^(p^(k+1)))).cost b)) ∈
        gridRelationLattice (p^(k+2)) := by
  obtain ⟨u,r,hu,he⟩ := primitive_word_factorization p k w
  obtain ⟨hchain,hcycle⟩ := nonprimitive_power_chain_reduction (Binary.P (p^(k+1)))
    (p^(k+1)) r w u b (fun g => Binary.torsion g) he
  rw [hchain]
  simp only [map_add,map_nsmul]
  exact (gridRelationLattice _).add_mem
    ((gridRelationLattice _).nsmul_mem (hprimitive b u hu) r)
    (hnorm b (Binary.P (p^(k+1)) w) _ hcycle)

#print axioms primitive_word_factorization
#print axioms all_power_pullback_of_primitive_and_norm

end BurnsideRankTwo
