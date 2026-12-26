module

public import BurnsideRankTwo.UniformFiber
public import BurnsideRankTwo.ScalarFiberIndex

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable {A C B D : Type*} [Fintype A] [Fintype C] [Fintype B] [Fintype D]

theorem uniformMapIndex
    (r : A → B) (s : C → D) (d e : ℕ) (hd : 0 < d) (he : 0 < e)
    (hrcard : ∀ b : B, Nat.card {a // r a=b} = d+1)
    (hscard : ∀ c : D, Nat.card {a // s a=c} = e+1)
    (same : B × Fin d ≃ D × Fin e)
    (F : (A → ℤ) →+ (C → ℤ)) (J : (C → ℤ) →+ (A → ℤ))
    (p k a b : ℕ) (hp : p.Prime)
    (hF : ∀ f : A → ℤ, (∀ x y, r x=r y → f x=f y) →
      ∀ x y, s x=s y → F f x=F f y)
    (hJ : ∀ g : C → ℤ, (∀ x y, s x=s y → g x=g y) →
      ∀ x y, r x=r y → J g x=J g y)
    (hJ₀ : ∀ g : C → ℤ, pushAlong s g=0 → pushAlong r (J g)=0)
    (hFJ : ∀ g : C → ℤ, ∀ x y, s x=s y →
      (F (J g) x - ((p^k : ℕ) : ℤ)*g x) =
      F (J g) y - ((p^k : ℕ) : ℤ)*g y)
    (hAdj : ∀ f g, (∑ x : C, F f x * g x) = ∑ x : A, f x * J g x)
    (hU : (d+1)^Fintype.card B = p^a)
    (hV : (e+1)^Fintype.card D = p^b) :
    ∃ t : ℕ,
      (quotientFiberMap D B e d
        ((coordReindex (uniformFiberEquiv r (d+1) hrcard)).symm.toAddMonoidHom.comp
          (J.comp (coordReindex (uniformFiberEquiv s (e+1) hscard)).toAddMonoidHom))).range.index = p^t ∧
        2*t+b = k*(Fintype.card B*d)+a := by
  classical
  let R := coordReindex (uniformFiberEquiv r (d+1) hrcard)
  let S := coordReindex (uniformFiberEquiv s (e+1) hscard)
  let Fr : FullFiber B d →+ FullFiber D e := S.symm.toAddMonoidHom.comp (F.comp R.toAddMonoidHom)
  let Jr : FullFiber D e →+ FullFiber B d := R.symm.toAddMonoidHom.comp (J.comp S.toAddMonoidHom)
  have diffR (f : A → ℤ) :
      fiberDiff B d (R.symm f) = 0 ↔ ∀ x y, r x=r y → f x=f y :=
    uniformFiber_diff_iff r d hrcard f
  have diffS (g : C → ℤ) :
      fiberDiff D e (S.symm g) = 0 ↔ ∀ x y, s x=s y → g x=g y :=
    uniformFiber_diff_iff s e hscard g
  have hhF : ∀ z, fiberDiff B d z = 0 → fiberDiff D e (Fr z) = 0 := by
    intro z hz
    have hh := (diffR (R z)).mp (by rwa [LinearEquiv.symm_apply_apply])
    exact (diffS (F (R z))).mpr (hF _ hh)
  have hhJ : ∀ z, fiberDiff D e z = 0 → fiberDiff B d (Jr z) = 0 := by
    intro z hz
    have hh := (diffS (S z)).mp (by rwa [LinearEquiv.symm_apply_apply])
    exact (diffR (J (S z))).mpr (hJ _ hh)
  have zeroR (f : A → ℤ) :
      R.symm f ∈ fiberZeroSum B d ↔ pushAlong r f = 0 := by
    change fiberSum B d (R.symm f) = 0 ↔ _
    have hh : fiberSum B d (R.symm f) = pushAlong r f := by
      funext y
      exact (uniformFiber_pushAlong r (d+1) hrcard f y).symm
    rw [hh]
  have zeroS (g : C → ℤ) :
      S.symm g ∈ fiberZeroSum D e ↔ pushAlong s g = 0 := by
    change fiberSum D e (S.symm g) = 0 ↔ _
    have hh : fiberSum D e (S.symm g) = pushAlong s g := by
      funext y
      exact (uniformFiber_pushAlong s (e+1) hscard g y).symm
    rw [hh]
  have hhJ₀ : ∀ z, z ∈ fiberZeroSum D e → Jr z ∈ fiberZeroSum B d := by
    intro z hz
    have hh := (zeroS (S z)).mp (by rwa [LinearEquiv.symm_apply_apply])
    exact (zeroR (J (S z))).mpr (hJ₀ _ hh)
  have hhFJ : ∀ y, quotientFiberMap B D d e Fr (quotientFiberMap D B e d Jr y) =
      ((p^k : ℕ) : ℤ) • y := by
    intro y
    change quotientFiberMap B D d e Fr (fiberDiff B d (Jr (fiberSection D e y))) = _
    rw [quotientFiberMap_descends B D d e Fr hhF]
    let g := S (fiberSection D e y)
    have hh : fiberDiff D e (S.symm (F (J g) - ((p^k : ℕ) : ℤ) • g)) = 0 := by
      apply (diffS _).mpr
      exact hFJ g
    rw [map_sub,map_zsmul,map_sub,map_zsmul,sub_eq_zero] at hh
    change fiberDiff D e (S.symm (F (J g))) =
      ((p^k : ℕ) : ℤ) • fiberDiff D e (S.symm g) at hh
    have hg : S.symm g = fiberSection D e y := LinearEquiv.symm_apply_apply S _
    rw [hg,fiberDiff_section] at hh
    have hcomp : Fr (Jr (fiberSection D e y)) = S.symm (F (J g)) := by
      change S.symm (F (R (R.symm (J g)))) = _
      rw [LinearEquiv.apply_symm_apply]
    rw [hcomp,hh]
  have hhAdj (f : FullFiber B d) (g : FullFiber D e) :
      (∑ x : D × Fin (e+1), Fr f x * g x) =
        ∑ x : B × Fin (d+1), f x * Jr g x := by
    calc
      _ = ∑ x : C, F (R f) x * S g x := by
        refine Fintype.sum_equiv (uniformFiberEquiv s (e+1) hscard).symm _ _ ?_
        intro x
        change F (R f) ((uniformFiberEquiv s (e+1) hscard).symm x) * g x =
          F (R f) ((uniformFiberEquiv s (e+1) hscard).symm x) *
          g ((uniformFiberEquiv s (e+1) hscard) ((uniformFiberEquiv s (e+1) hscard).symm x))
        rw [Equiv.apply_symm_apply]
      _ = ∑ x : A, R f x * J (S g) x := hAdj _ _
      _ = _ := by
        refine Fintype.sum_equiv (uniformFiberEquiv r (d+1) hrcard) _ _ ?_
        intro x
        change f ((uniformFiberEquiv r (d+1) hrcard) x) * J (S g) x =
          f ((uniformFiberEquiv r (d+1) hrcard) x) *
          J (S g) ((uniformFiberEquiv r (d+1) hrcard).symm ((uniformFiberEquiv r (d+1) hrcard) x))
        rw [Equiv.symm_apply_apply]
  exact scalarIndex_from_fiber_maps d e hd he same Fr Jr p k a b hp hhJ hhJ₀ hhFJ hhAdj hU hV

end BurnsideRankTwo
