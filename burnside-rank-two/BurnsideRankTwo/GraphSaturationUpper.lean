module

public import BurnsideRankTwo.GraphCharacters
public import BurnsideRankTwo.PowerRows
public import BurnsideRankTwo.PrimitiveKernel

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088
open scoped BigOperators

variable {D R : Type} [Group D] [CommRing R] [IsDomain R]

def scaleHom (r : R) : (R × R) →+ (R × R) where
  toFun := pairScale r
  map_zero' := by simp [pairScale]
  map_add' x y := by simp [pairScale,mul_add]

def charCycleKernel (p : Words 2 →* D) (χ : D →* R) : AddSubgroup (R × R) :=
  linearKernel (χ (p (FreeGroup.of 0))-1) (χ (p (FreeGroup.of 1))-1)

def scaledCharKernel (p : Words 2 →* D) (χ : D →* R) (n : ℕ) : AddSubgroup (R × R) :=
  (charCycleKernel p χ).map (scaleHom (n : R))

theorem pairScale_kernel (p : Words 2 →* D) (χ : D →* R) (r : R) (v : R × R)
    (hv : v ∈ charCycleKernel p χ) :
    pairScale r v ∈ charCycleKernel p χ := by
  change (χ (p (FreeGroup.of 0))-1)*v.1 + (χ (p (FreeGroup.of 1))-1)*v.2=0 at hv
  change (χ (p (FreeGroup.of 0))-1)*(r*v.1) +
      (χ (p (FreeGroup.of 1))-1)*(r*v.2)=0
  linear_combination r*hv

theorem charTrace_in_kernel (p : Words 2 →* D) (χ : D →* R) (w : Words 2)
    (hw : χ (p w)=1) : C p (charEdgeEval χ) 1 w ∈ charCycleKernel p χ := by
  have he := charTrace_boundary p χ 1 w
  rw [one_mul, hw, map_one, sub_self] at he
  exact he

theorem charCycle_in_kernel (p : Words 2 →* D) (χ : D →* R) (e : Edges D 2)
    (he : e ∈ (edgeBoundary p).ker) : charEdgeEval χ e ∈ charCycleKernel p χ := by
  have h := char_boundary_eval p χ e
  change edgeBoundary p e = 0 at he
  rw [he,map_zero] at h
  exact h.symm

theorem charPower_in_scaledKernel (p : Words 2 →* D) (χ : D →* R) (n : ℕ)
    (hexp : ∀ g : D, g^n=1) (w : Words 2) (t : D) :
    charEdgeEval χ ((trace p (w^n)).cost t) ∈ scaledCharKernel p χ n := by
  classical
  have hn : χ (p w)^n=1 := by rw [← map_pow, hexp, map_one]
  change C p (charEdgeEval χ) t (w^n) ∈ _
  rw [charPower_eval, domain_root_norm _ _ hn]
  by_cases hw : χ (p w)=1
  · rw [if_pos hw]
    refine ⟨pairScale (χ t) (C p (charEdgeEval χ) 1 w), 
      pairScale_kernel p χ _ _ (charTrace_in_kernel p χ w hw), ?_⟩
    change pairScale (n : R) (pairScale (χ t) (C p (charEdgeEval χ) 1 w)) = _
    apply Prod.ext <;> simp [pairScale] <;> ring
  · rw [if_neg hw, mul_zero]
    rw [pairScale_zero]
    exact (scaledCharKernel p χ n).zero_mem

theorem charNorm_in_scaledKernel (p : Words 2 →* D) (χ : D →* R) (n : ℕ)
    (hexp : ∀ g : D, g^n=1) (t g : D) (e : Edges D 2) (he : e ∈ (edgeBoundary p).ker) :
    charEdgeEval χ (translatedNorm t g n e) ∈ scaledCharKernel p χ n := by
  classical
  have hn : χ g^n=1 := by rw [← map_pow, hexp, map_one]
  rw [charNorm_eval, domain_root_norm _ _ hn]
  by_cases hw : χ g=1
  · rw [if_pos hw]
    refine ⟨pairScale (χ t) (charEdgeEval χ e), 
      pairScale_kernel p χ _ _ (charCycle_in_kernel p χ e he), ?_⟩
    change pairScale (n : R) (pairScale (χ t) (charEdgeEval χ e)) = _
    apply Prod.ext <;> simp [pairScale] <;> ring
  · rw [if_neg hw,mul_zero]
    rw [pairScale_zero]
    exact (scaledCharKernel p χ n).zero_mem

theorem charRelation_in_scaledKernel (p : Words 2 →* D) (s : D → Words 2)
    (hs : ∀ a, p (s a)=a) (χ : D →* R) (n : ℕ) (hexp : ∀ g : D, g^n=1)
    (e : Edges D 2) (he : e ∈ cycleRelations p s n) :
    charEdgeEval χ e ∈ scaledCharKernel p χ n := by
  have hle : cycleRelations p s n ≤ (scaledCharKernel p χ n).comap (charEdgeEval χ) := by
    rw [cycleRelations_eq_power_norm_span p s hs n, AddSubgroup.closure_le]
    rintro _ (⟨⟨t,w⟩,rfl⟩ | ⟨t,g,c,hc,rfl⟩)
    · exact charPower_in_scaledKernel p χ n hexp w t
    · exact charNorm_in_scaledKernel p χ n hexp t g c hc
  exact hle he

end BurnsideRankTwo
