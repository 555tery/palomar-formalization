module

public import Erdos160.BohrRegularity
public import Erdos160.InitialDensity
/-!
# Doubling as a transport of the entire Bohr family on an odd cycle

All character families are finite sets of honest complex monoid homomorphisms.
The old and new families have identical ranks and all radii have the same
cardinalities, not merely a comparison at one scale.
-/

@[expose] public section

noncomputable section

open Finset

namespace Erdos160

variable {N : ℕ} [NeZero N]

def doubleMulEquiv (hodd : Odd N) : Multiplicative (ZMod N) ≃* Multiplicative (ZMod N) := by
  let f : Multiplicative (ZMod N) →* Multiplicative (ZMod N) :=
    { toFun := fun x => x*x
      map_one' := one_mul _
      map_mul' := fun x y => by ac_rfl }
  have hunit : IsUnit (2 : ZMod N) := by
    simpa using (ZMod.isUnit_iff_coprime 2 N).mpr (Nat.coprime_two_left.mpr hodd)
  have hinj : Function.Injective f := by
    intro x y he
    apply Multiplicative.toAdd.injective
    apply hunit.mul_right_inj.mp
    rw [two_mul,two_mul]
    exact congrArg Multiplicative.toAdd he
  exact MulEquiv.ofBijective f ⟨hinj,Finite.surjective_of_injective hinj⟩

@[simp] theorem doubleMulEquiv_ofAdd (hodd : Odd N) (x : ZMod N) :
    doubleMulEquiv hodd (Multiplicative.ofAdd x) = Multiplicative.ofAdd (x+x) := rfl

def halfChar (hodd : Odd N) :
    (Multiplicative (ZMod N) →* ℂ) ↪ (Multiplicative (ZMod N) →* ℂ) where
  toFun γ := γ.comp (doubleMulEquiv hodd).symm.toMonoidHom
  inj' := by
    intro γ χ he
    apply DFunLike.ext
    intro x
    obtain ⟨y,rfl⟩ := (doubleMulEquiv hodd).symm.surjective x
    exact DFunLike.congr_fun he y

theorem doubled_cyclicBohr_eq (hodd : Odd N)
    (Λ : Finset (Multiplicative (ZMod N) →* ℂ)) (r : ℝ) :
    doubled (cyclicBohr Λ r) = cyclicBohr (Λ.map (halfChar hodd)) r := by
  ext x
  rw [doubled, mem_image, mem_cyclicBohr]
  constructor
  · rintro ⟨y,hy,rfl⟩ χ hχ
    obtain ⟨γ,hγ,rfl⟩ := mem_map.mp hχ
    change ‖1-γ ((doubleMulEquiv hodd).symm (doubleMulEquiv hodd (Multiplicative.ofAdd y)))‖ ≤ r
    rw [MulEquiv.symm_apply_apply]
    exact mem_cyclicBohr.mp hy γ hγ
  · intro hx
    let y := (doubleMulEquiv hodd).symm (Multiplicative.ofAdd x)
    refine ⟨Multiplicative.toAdd y, mem_cyclicBohr.mpr ?_, ?_⟩
    · exact fun γ hγ => hx _ (mem_map_of_mem (halfChar hodd) hγ)
    · exact congrArg Multiplicative.toAdd ((doubleMulEquiv hodd).apply_symm_apply
        (Multiplicative.ofAdd x))

theorem doubled_regular (hodd : Odd N) (Λ : Finset (Multiplicative (ZMod N) →* ℂ)) :
    ∃ Λ', Λ'.card = Λ.card ∧ bohrRank Λ' = bohrRank Λ ∧
      (∀ r : ℝ, doubled (cyclicBohr Λ r) = cyclicBohr Λ' r) ∧
      (∀ r : ℝ, BohrRegular Λ r → BohrRegular Λ' r) := by
  let Λ' := Λ.map (halfChar hodd)
  have he : bohrRank Λ' = bohrRank Λ := by simp [Λ',bohrRank]
  have hc (r : ℝ) : (bohr Λ' r).ncard = (bohr Λ r).ncard := by
    rw [← cyclicBohr_card, ← cyclicBohr_card]
    exact (congrArg Finset.card (doubled_cyclicBohr_eq hodd Λ r).symm).trans
      (doubled_card hodd _)
  refine ⟨Λ',card_map _,he,doubled_cyclicBohr_eq hodd Λ,?_⟩
  intro r h
  refine ⟨h.1, ?_⟩
  intro u hu
  rw [he] at hu
  rw [he,hc,hc]
  exact h.2 u hu

end Erdos160

#print axioms Erdos160.doubled_regular
