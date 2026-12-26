module

public import BurnsideRankTwo.CosetBlockNormIndex
public import BurnsideRankTwo.RankTwoNormGeometry

@[expose] public section

namespace BurnsideRankTwo

def residuePrimeRing (p k : ℕ) : ZMod (p^(k+1)) →+* ZMod p :=
  ZMod.castHom (by
    simpa only [pow_one] using (pow_dvd_pow p (show 1 ≤ k+1 by omega))) _

def residuePrimePlane (p k : ℕ) : NormPlane p (k+1) →+ (ZMod p × ZMod p) where
  toFun x := (residuePrimeRing p k x.1,residuePrimeRing p k x.2)
  map_zero' := by simp
  map_add' x y := by simp

theorem residuePrimePlane_surjective (p k : ℕ) :
    Function.Surjective (residuePrimePlane p k) := by
  have hr : Function.Surjective (residuePrimeRing p k) := ZMod.castHom_surjective _
  intro b
  obtain ⟨x,hx⟩ := hr b.1
  obtain ⟨y,hy⟩ := hr b.2
  exact ⟨(x,y),Prod.ext hx hy⟩

theorem residuePrime_zero_iff_nonunit (p k : ℕ) (hp : p.Prime) (x : ZMod (p^(k+1))) :
    residuePrimeRing p k x = 0 ↔ ¬ IsUnit x := by
  classical
  letI : NeZero (p^(k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨a,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast,ZMod.natCast_eq_zero_iff,
    ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega),not_not]

theorem inflate_range_eq_residue_kernel (p k : ℕ) (hp : p.Prime) :
    (inflateNormPlane p k hp).range = (residuePrimePlane p k).ker := by
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    change (residuePrimeRing p k (inflate p k v.1),residuePrimeRing p k (inflate p k v.2)) = (0,0)
    exact Prod.ext ((residuePrime_zero_iff_nonunit p k hp _).2 (inflate_nonunit p k hp _))
      ((residuePrime_zero_iff_nonunit p k hp _).2 (inflate_nonunit p k hp _))
  · intro hx
    change residuePrimePlane p k x = 0 at hx
    have hx1 : residuePrimeRing p k x.1 = 0 := congrArg Prod.fst hx
    have hx2 : residuePrimeRing p k x.2 = 0 := congrArg Prod.snd hx
    obtain ⟨a,ha⟩ := inflate_surj_nonunit p k hp x.1 ((residuePrime_zero_iff_nonunit p k hp _).1 hx1)
    obtain ⟨b,hb⟩ := inflate_surj_nonunit p k hp x.2 ((residuePrime_zero_iff_nonunit p k hp _).1 hx2)
    exact ⟨(a,b),Prod.ext ha hb⟩

theorem inflatedCyclicRange_eq_embedded (p k : ℕ) (hp : p.Prime) :
    (Set.range fun v : NormPlane p k => AddSubgroup.zmultiples (inflateNormPlane p k hp v)) =
      embeddedNormFamily (inflateNormPlane p k hp) (Set.range fun v : NormPlane p k => AddSubgroup.zmultiples v) := by
  ext K
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨AddSubgroup.zmultiples v,⟨v,rfl⟩,(AddMonoidHom.map_zmultiples _ _).symm⟩
  · rintro ⟨K',⟨v,rfl⟩,rfl⟩
    exact ⟨v,(AddMonoidHom.map_zmultiples _ _).symm⟩

theorem rank_two_embedded_norm_index (p k : ℕ) (hp : p.Prime)
    [NeZero (p^k)] [NeZero (p^(k+1))] :
    (weightedNormLattice (p^k) ((Set.range fun v : NormPlane p k => AddSubgroup.zmultiples (inflateNormPlane p k hp v)))).index =
      (weightedNormLattice (p^k) (Set.range fun v : NormPlane p k => AddSubgroup.zmultiples v)).index ^ (p*p) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  rw [inflatedCyclicRange_eq_embedded]
  let s : ZMod p × ZMod p → NormPlane p (k+1) :=
    fun c => Classical.choose (residuePrimePlane_surjective p k c)
  have hs : ∀ c, residuePrimePlane p k (s c) = c :=
    fun c => Classical.choose_spec (residuePrimePlane_surjective p k c)
  rw [embedded_norm_lattice_index (residuePrimePlane p k) (inflateNormPlane p k hp)
    (inflateNormPlane_injective p k hp) (inflate_range_eq_residue_kernel p k hp) s hs,
    Nat.card_prod,Nat.card_eq_fintype_card (α := ZMod p),ZMod.card]

#print axioms rank_two_embedded_norm_index

end BurnsideRankTwo
