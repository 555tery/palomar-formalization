module

public import BurnsideRankTwo.RankTwoScalarIndex
public import BurnsideRankTwo.RankTwoScalarPeriodicIndex
public import BurnsideRankTwo.RankTwoScalarDecomposition
public import BurnsideRankTwo.PrimeNormBase
public import BurnsideRankTwo.PrimeIndex

@[expose] public section
namespace BurnsideRankTwo

noncomputable def scalarIndex (p k : ℕ) : ℕ :=
  (weightedNormLattice (p^k) (cyclicNormFamily (NormPlane p k))).index

theorem scalar_index_factor (p k : ℕ) [Fact p.Prime] :
  ∃ t : ℕ, scalarIndex p (k+2) = p^t * scalarIndex p k ^ (p^2) ∧
  2*t + (p+1)*(p^(k+1))^2 =
    (k+2)*((p^(k+1))^2*(p^2-1)) + 2*(p^(k+1))^2 := by
  obtain ⟨t,htop,ht⟩ := scalarTop_index p (k+1)
  refine ⟨t,?_,by simpa [Nat.add_assoc] using ht⟩
  unfold scalarIndex
  rw [split_index _ (periodicFunctions (reducePlane p (k+1)))]
  rw [rank_two_norm_join_periodic p k]
  rw [htop, AddSubgroup.inf_relIndex_right, rank_two_scalar_periodic_relIndex]

theorem scalar_index_zero (p : ℕ) : scalarIndex p 0 = 1 := by
  classical
  letI : Subsingleton (NormPlane p 0) := by
    change Subsingleton (ZMod 1 × ZMod 1)
    infer_instance
  have hK : AddSubgroup.zmultiples (0 : NormPlane p 0) = ⊥ := by
    apply le_antisymm _ bot_le
    rw [AddSubgroup.zmultiples_le]
    exact AddSubgroup.zero_mem _
  have hcard : Nat.card (⊥ : AddSubgroup (NormPlane p 0)) = 1 := by simp
  have hw : weightedNorm (p^0) (⊥ : AddSubgroup (NormPlane p 0)) = 1 := by
    change weightedNorm 1 (⊥ : AddSubgroup (NormPlane p 0)) = 1
    rw [weightedNorm,hcard,Nat.div_one,Nat.cast_one,one_smul]
    funext x
    have hx : x = 0 := Subsingleton.elim x 0
    simp [subgroupIndicator,hx]
  have hone : (1 : NormPlane p 0 → ℤ) ∈
      weightedNormLattice (p^0) (cyclicNormFamily (NormPlane p 0)) := by
    have hg := weightedNormLattice_gen (p^0) (cyclicNormFamily (NormPlane p 0))
      ⊥ (show (⊥ : AddSubgroup (NormPlane p 0)) ∈ cyclicNormFamily (NormPlane p 0) from ⟨0,hK⟩) 0
    simpa only [translateArray_zero,hw] using hg
  have htop : weightedNormLattice (p^0) (cyclicNormFamily (NormPlane p 0)) = ⊤ := by
    apply top_unique
    intro f hf
    have hmem := (weightedNormLattice (p^0) (cyclicNormFamily (NormPlane p 0))).zsmul_mem hone (f 0)
    have he : f = (f 0) • (1 : NormPlane p 0 → ℤ) := by
      funext x
      have hx : x = 0 := Subsingleton.elim x 0
      subst x
      simp
    rw [he]
    exact hmem
  unfold scalarIndex
  rw [htop,AddSubgroup.index_top]

theorem scalar_index_one (p : ℕ) [Fact p.Prime] :
  scalarIndex p 1 = p^(p*(p-1)/2) := by
  let n := p^(0+1)
  have hn : n = p := by simp [n]
  have hnprime : n.Prime := by rw [hn]; exact Fact.out
  letI : Fact n.Prime := ⟨hnprime⟩
  have he : weightedNormLattice n (cyclicNormFamily (ZMod n × ZMod n)) =
      directionSum (directionLine (R := ZMod n)) := by
    exact prime_full_norm_eq_directionSum p
  change (weightedNormLattice n (cyclicNormFamily (ZMod n × ZMod n))).index =
    p^(p*(p-1)/2)
  rw [he, ← primeLineLattice_eq_directionSum n, primeLineLattice_index n,hn]

#print axioms scalar_index_factor
#print axioms scalar_index_one
end BurnsideRankTwo
