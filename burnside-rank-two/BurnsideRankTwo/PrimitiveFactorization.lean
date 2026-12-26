module

public import BurnsideRankTwo.InflatedNormLattice
public import BurnsideRankTwo.ReductionFibers

@[expose] public section

namespace BurnsideRankTwo

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem inflate_reduce_eq_smul (p k : ℕ) [Fact p.Prime] (x : ZMod (p^(k+1))) :
    inflate p k (reduceRing p k x) = p • x := by
  obtain ⟨a,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [reduceRing_natCast,inflate_natCast,nsmul_eq_mul,Nat.cast_mul]

theorem inflatePlane_reduce_eq_smul (p k : ℕ) [Fact p.Prime] (v : NormPlane p (k+1)) :
    inflateNormPlane p k Fact.out (reducePlane p k v) = p • v := by
  apply Prod.ext
  · exact inflate_reduce_eq_smul p k v.1
  · exact inflate_reduce_eq_smul p k v.2

theorem primitive_factorization (p k : ℕ) [Fact p.Prime] (h : NormPlane p (k+1)) :
    ∃ g : NormPlane p (k+1), ∃ r : ℕ, (IsUnit g.1 ∨ IsUnit g.2) ∧ h = r • g := by
  have hp : p.Prime := Fact.out
  induction k with
  | zero =>
    by_cases hu : IsUnit h.1 ∨ IsUnit h.2
    · exact ⟨h,1,hu,by simp⟩
    · push_neg at hu
      obtain ⟨x,hx⟩ := inflate_surj_nonunit p 0 hp h.1 hu.1
      obtain ⟨y,hy⟩ := inflate_surj_nonunit p 0 hp h.2 hu.2
      have hx0 : x=0 := by
        change (x : ZMod 1)=0
        exact @Subsingleton.elim (ZMod 1) inferInstance x 0
      have hy0 : y=0 := by
        change (y : ZMod 1)=0
        exact @Subsingleton.elim (ZMod 1) inferInstance y 0
      have h0 : h=0 := by
        have hh : h=inflateNormPlane p 0 hp (x,y) := Prod.ext hx.symm hy.symm
        have hz : ((x,y) : NormPlane p 0)=0 := Prod.ext hx0 hy0
        rw [hh,hz,map_zero]
      exact ⟨(1,0),0,Or.inl isUnit_one,by simpa using h0⟩
  | succ k ih =>
    by_cases hu : IsUnit h.1 ∨ IsUnit h.2
    · exact ⟨h,1,hu,by simp⟩
    · push_neg at hu
      obtain ⟨x,hx⟩ := inflate_surj_nonunit p (k+1) hp h.1 hu.1
      obtain ⟨y,hy⟩ := inflate_surj_nonunit p (k+1) hp h.2 hu.2
      let v : NormPlane p (k+1) := (x,y)
      have hv : h = inflateNormPlane p (k+1) hp v := Prod.ext hx.symm hy.symm
      obtain ⟨g,r,hg,hr⟩ := ih v
      obtain ⟨G,hG⟩ := reducePlane_surjective p (k+1) g
      have hGunit : IsUnit G.1 ∨ IsUnit G.2 := by
        have hl : IsUnit (reducePlane p (k+1) G).1 ∨
            IsUnit (reducePlane p (k+1) G).2 := hG.symm ▸ hg
        rcases hl with h1|h2
        · exact Or.inl ((reduction_unit_iff p k hp G.1).mp h1)
        · exact Or.inr ((reduction_unit_iff p k hp G.2).mp h2)
      refine ⟨G,r*p,hGunit,?_⟩
      rw [hv,hr,map_nsmul,← hG,inflatePlane_reduce_eq_smul,smul_smul]

theorem full_norm_le_inflated_lower_norms (p k : ℕ) [Fact p.Prime] :
    weightedNormLattice (p^(k+1)) (cyclicNormFamily (NormPlane p (k+1))) ≤
      weightedNormLattice (p^k) (inflatedCyclicFamily p k Fact.out) := by
  classical
  have hp : p.Prime := Fact.out
  rw [weightedNormLattice,AddSubgroup.closure_le]
  rintro _ ⟨K,⟨v,rfl⟩,a,rfl⟩
  apply weightedNormLattice_translate
  rcases cyclic_pair_primitive_or_inflated p k hp v with ⟨i,hi⟩ | ⟨w,hw⟩
  · rw [hi,weightedNorm,normDirection_card p k hp i,Nat.div_self (pow_pos hp.pos _),
      Nat.cast_one,one_smul]
    exact primitive_le_inflated_lower_norms p k hp
      (single_direction_mem directionLine i _ (subgroupIndicator_invariant _))
  · rw [hw]
    let L := AddSubgroup.zmultiples (inflateNormPlane p k hp w)
    have hd : Nat.card L ∣ p^k := inflated_cyclic_card_divides_exponent p k hp w
    have he : p^(k+1) / Nat.card L = p * (p^k / Nat.card L) := by
      calc
        _ = (p * p^k) / Nat.card L := congrArg (fun z : ℕ => z / Nat.card L) (pow_succ' p k)
        _ = _ := Nat.mul_div_assoc _ hd
    have hm : weightedNorm (p^k) L ∈ weightedNormLattice (p^k) (inflatedCyclicFamily p k hp) := by
      have hh := weightedNormLattice_gen (p^k) (inflatedCyclicFamily p k hp) L ⟨w,rfl⟩ 0
      simpa only [translateArray_zero] using hh
    change weightedNorm (p^(k+1)) L ∈ weightedNormLattice (p^k) (inflatedCyclicFamily p k hp)
    have hsmul : weightedNorm (p^(k+1)) L = (p : ℤ) • weightedNorm (p^k) L := by
      unfold weightedNorm
      rw [he,Nat.cast_mul,mul_smul]
    rw [hsmul]
    exact (weightedNormLattice (p^k) (inflatedCyclicFamily p k hp)).zsmul_mem hm _

#print axioms primitive_factorization
#print axioms full_norm_le_inflated_lower_norms

end BurnsideRankTwo
