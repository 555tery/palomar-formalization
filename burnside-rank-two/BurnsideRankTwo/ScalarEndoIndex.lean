module

public import BurnsideRankTwo.ScalarTranspose
public import BurnsideRankTwo.ScalarGram

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators Matrix

theorem toMatrix'_dual_eq_transpose {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (F : (ι → ℤ) →ₗ[ℤ] (κ → ℤ))
    (D : (κ → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hAdj : ∀ f g, (∑ i, F f i * g i) = ∑ j, f j * D g j) :
    LinearMap.toMatrix' D = (LinearMap.toMatrix' F)ᵀ := by
  ext i j
  have hh := hAdj (Pi.single i (1 : ℤ)) (Pi.single j (1 : ℤ))
  simpa [LinearMap.toMatrix'_apply, Matrix.transpose_apply, Pi.single_apply,
    mul_ite, ite_mul] using hh.symm

theorem scalarIndex_via_endos {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (F J U V D : Module.End ℤ (ι → ℤ)) (p k a b : ℕ) (hp : p.Prime)
    (hFJ : F.comp J = ((p^k : ℕ) : ℤ) • LinearMap.id)
    (hJV : J.comp V = U.comp D)
    (hAdj : ∀ f g, (∑ i, F f i * g i) = ∑ j, f j * D g j)
    (hU : U.range.toAddSubgroup.index = p^a)
    (hV : V.range.toAddSubgroup.index = p^b)
    (hUi : Function.Injective U) (hVi : Function.Injective V) :
    ∃ t : ℕ, J.range.toAddSubgroup.index = p^t ∧
      2*t+b = k*Fintype.card ι+a := by
  have hJi : Function.Injective J := by
    intro x y he
    have hh := congrArg F he
    have hs (z : ι → ℤ) := DFunLike.congr_fun hFJ z
    change (F.comp J) x = (F.comp J) y at hh
    rw [hs,hs] at hh
    funext i
    have h := congrFun hh i
    change ((p^k : ℕ) : ℤ) * x i = ((p^k : ℕ) : ℤ) * y i at h
    exact mul_left_cancel₀ (by exact_mod_cast pow_ne_zero k hp.ne_zero) h
  have hDetD : LinearMap.det D = LinearMap.det F := by
    rw [← LinearMap.det_toMatrix' D, toMatrix'_dual_eq_transpose F D hAdj,
      Matrix.det_transpose, LinearMap.det_toMatrix']
  have hDet : (LinearMap.det F).natAbs * (LinearMap.det J).natAbs =
      p^(k*Fintype.card ι) := by
    have hh := congrArg (fun f : Module.End ℤ (ι → ℤ) => (LinearMap.det f).natAbs) hFJ
    change (LinearMap.det (F.comp J)).natAbs =
      (LinearMap.det (((p^k : ℕ) : ℤ) • (LinearMap.id : Module.End ℤ (ι → ℤ)))).natAbs at hh
    rw [LinearMap.det_comp, Int.natAbs_mul, LinearMap.det_smul,
      LinearMap.det_id, mul_one, Int.natAbs_pow] at hh
    simpa [pow_mul] using hh
  have hDet' : (LinearMap.det J).natAbs * p^b =
      p^a * (LinearMap.det F).natAbs := by
    rw [index_range_det U hUi] at hU
    rw [index_range_det V hVi] at hV
    have hh := congrArg (fun f : Module.End ℤ (ι → ℤ) => (LinearMap.det f).natAbs) hJV
    change (LinearMap.det (J.comp V)).natAbs = (LinearMap.det (U.comp D)).natAbs at hh
    rw [LinearMap.det_comp, LinearMap.det_comp, Int.natAbs_mul, Int.natAbs_mul,
      hU,hV,hDetD] at hh
    exact hh
  have hs : (LinearMap.det J).natAbs^2 * p^b = p^(k*Fintype.card ι+a) := by
    calc
      _ = (LinearMap.det J).natAbs * ((LinearMap.det J).natAbs * p^b) := by ring
      _ = ((LinearMap.det F).natAbs * (LinearMap.det J).natAbs) * p^a := by rw [hDet']; ring
      _ = _ := by rw [hDet, ← pow_add]
  rw [index_range_det J hJi]
  exact pPower_from_square p (LinearMap.det J).natAbs _ _ hp hs

end BurnsideRankTwo
