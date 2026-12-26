module

public import BurnsideRankTwo.GridLowerBridge
public import BurnsideRankTwo.PeriodicLiftNorm
public import BurnsideRankTwo.SignedProductBoundaryIndex

@[expose] public section
namespace BurnsideRankTwo
open OMA.S_mo_485088 GridContraction

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

noncomputable def gridEdgeArrayEquiv (n : ℕ) [NeZero n] :
    Edges (Grid n) 2 ≃+ (((ZMod n × ZMod n) → ℤ) × ((ZMod n × ZMod n) → ℤ)) :=
  (edgeRelabel (binaryGridMulEquiv n) 2).symm.trans (binaryEdgeArray n)

theorem gridEdgePullback_injective {A B : Type*} (q : A → B)
    (hq : Function.Surjective q) :
    Function.Injective (gridEdgePullback q) := by
  intro x y h
  apply Prod.ext
  · funext b
    obtain ⟨a,rfl⟩ := hq b
    exact congrFun (congrArg Prod.fst h) a
  · funext b
    obtain ⟨a,rfl⟩ := hq b
    exact congrFun (congrArg Prod.snd h) a

/-- Concrete injective periodic pullback from lower integral grid cycles to
upper analytic edge chains. This is a map on actual chains, not a cardinality
or abstract index witness. -/
noncomputable def signedPeriodicCyclePullback (p k : ℕ) [Fact p.Prime] :
    (edgeBoundary (gridProjection (p^(k+1)))).ker →+
      Edges (Binary.A (p^(k+2))) 2 :=
  (binaryEdgeArray (p^(k+2))).symm.toAddMonoidHom.comp
    ((gridEdgePullback (reducePlane p (k+1))).comp
      ((gridEdgeArrayEquiv (p^(k+1))).toAddMonoidHom.comp
        (edgeBoundary (gridProjection (p^(k+1)))).ker.subtype))

theorem signedPeriodicCyclePullback_injective (p k : ℕ) [Fact p.Prime] :
    Function.Injective (signedPeriodicCyclePullback p k) := by
  intro x y h
  apply Subtype.ext
  apply (gridEdgeArrayEquiv (p^(k+1))).injective
  apply gridEdgePullback_injective (reducePlane p (k+1)) (reducePlane_surjective p (k+1))
  apply (binaryEdgeArray (p^(k+2))).symm.injective
  exact h

#print axioms signedPeriodicCyclePullback_injective
end BurnsideRankTwo
