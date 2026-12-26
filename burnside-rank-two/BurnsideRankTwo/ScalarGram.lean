module

public import Mathlib

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators Matrix

noncomputable def fiberGram (t : ℕ) (c : ℚ) : Matrix (Fin t) (Fin t) ℚ :=
  1 + Matrix.of (fun _ _ => c)

theorem det_fiberGram (t : ℕ) (c : ℚ) :
    (fiberGram t c).det = 1 + t * c := by
  let u : Fin t → ℚ := fun _ => c
  let v : Fin t → ℚ := fun _ => 1
  have he : Matrix.replicateCol Unit u * Matrix.replicateRow Unit v =
      Matrix.of (fun _ _ => c) := by
    ext i j
    simp [Matrix.mul_apply, u, v]
  rw [fiberGram, ← he, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, u, v, mul_comm]

theorem det_projectedFiberGram (d : ℕ) (hd : 0 < d) :
    (fiberGram (d-1) (-(1/(d : ℚ)))).det = 1 / (d : ℚ) := by
  rw [det_fiberGram, Nat.cast_sub (by omega : 1 ≤ d)]
  have hn : (d : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  field_simp
  ring

theorem det_scaledProjectedBlocks (b d : ℕ) (hd : 0 < d) (s : ℚ) :
    (Matrix.blockDiagonal (fun _ : Fin b =>
      s • fiberGram (d-1) (-(1/(d : ℚ))))).det =
      (s^(d-1) / (d : ℚ))^b := by
  rw [Matrix.det_blockDiagonal]
  simp only [Matrix.det_smul, Fintype.card_fin, det_projectedFiberGram d hd, Finset.prod_const, Finset.card_univ]
  rw [div_eq_mul_inv]
  simp [div_eq_mul_inv]

theorem index_range_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Module.End ℤ (ι → ℤ)) (hf : Function.Injective f) :
    f.range.toAddSubgroup.index = (LinearMap.det f).natAbs := by
  let e : (ι → ℤ) ≃ₗ[ℤ] f.range := LinearEquiv.ofInjective f hf
  have hcomp : f.range.subtype ∘ₗ AddMonoidHom.toIntLinearMap
      (e : (ι → ℤ) →+ f.range) = f := by
    ext x i
    rfl
  change Nat.card ((ι → ℤ) ⧸ f.range) = _
  rw [← Submodule.natAbs_det_equiv f.range e, hcomp]

theorem gram_det_change {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G M : Matrix ι ι ℚ) :
    (Mᵀ * G * M).det = M.det^2 * G.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

theorem gram_index_square {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Module.End ℤ (ι → ℤ)) (hf : Function.Injective f)
    (G : Matrix ι ι ℚ)
    (M : Matrix ι ι ℚ)
    (hM : M = (LinearMap.toMatrix (Pi.basisFun ℤ ι) (Pi.basisFun ℤ ι) f).map
      (fun x : ℤ => (x : ℚ))) :
    (Mᵀ * G * M).det = (f.range.toAddSubgroup.index : ℚ)^2 * G.det := by
  rw [gram_det_change, index_range_det f hf, hM, ← Int.cast_det,
    LinearMap.det_toMatrix]
  rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]

end BurnsideRankTwo
