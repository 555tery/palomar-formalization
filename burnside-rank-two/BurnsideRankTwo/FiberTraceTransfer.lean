module

public import BurnsideRankTwo.PowerLiftBlocks

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088
open scoped BigOperators

variable {A B : Type} [Group A] [Group B] [Fintype A] [DecidableEq B] {d : ℕ}

noncomputable def coverTransfer (φ : A →* B) : Edges B d →+ Edges A d := by
  classical
  exact FreeAbelianGroup.lift fun z =>
    ∑ a : A, if φ a = z.1 then FreeAbelianGroup.of (a,z.2) else 0

theorem fiber_sum_shift (φ : A →* B) (b : B) (g : A) (F : A → Edges A d) :
    (∑ a : A, if φ a = b then F (a*g) else 0) =
      ∑ a : A, if φ a = b*φ g then F a else 0 := by
  classical
  let e : A ≃ A :=
    { toFun := fun a => a*g
      invFun := fun a => a*g⁻¹
      left_inv := fun a => by simp
      right_inv := fun a => by simp }
  refine Fintype.sum_equiv e _ _ ?_
  intro a
  change (if φ a = b then F (a*g) else 0) =
    (if φ (a*g) = b*φ g then F (a*g) else 0)
  simp only [map_mul,mul_right_cancel_iff]

noncomputable def coverFiberTrace (P : Words d →* A) (φ : A →* B)
    (b : B) (w : Words d) : Edges A d := by
  classical
  exact ∑ a : A, if φ a = b then C P (AddMonoidHom.id _) a w else 0

theorem coverFiberTrace_mul (P : Words d →* A) (φ : A →* B)
    (b : B) (u v : Words d) :
    coverFiberTrace P φ b (u*v) =
      coverFiberTrace P φ b u + coverFiberTrace P φ (b*φ (P u)) v := by
  classical
  unfold coverFiberTrace
  simp_rw [cmul]
  calc
    _ = (∑ a : A, if φ a = b then C P (AddMonoidHom.id _) a u else 0) +
        (∑ a : A, if φ a = b then C P (AddMonoidHom.id _) (a*P u) v else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      split_ifs <;> simp
    _ = _ := by
      rw [fiber_sum_shift φ b (P u) (fun a => C P (AddMonoidHom.id _) a v)]

/-- Pulling back a path along a finite group cover gives exactly the
sum of all lifted paths, with no choice of representative. -/
theorem coverTransfer_trace (P : Words d →* A) (φ : A →* B) (b : B) (w : Words d) :
    coverTransfer φ ((trace (φ.comp P) w).cost b) = coverFiberTrace P φ b w := by
  classical
  let Q := φ.comp P
  let T := fun b v => C Q (coverTransfer φ) b v - coverFiberTrace P φ b v
  apply sub_eq_zero.mp
  apply extend Q T _ _ w b
  · intro a u v
    simp only [T,cmul,coverFiberTrace_mul, Q, MonoidHom.comp_apply]
    abel
  · intro a i
    change C Q (coverTransfer φ) a (FreeGroup.of i) -
      (∑ x : A, if φ x = a then C P (AddMonoidHom.id _) x (FreeGroup.of i) else 0) = 0
    simp only [cgen, AddMonoidHom.id_apply]
    simp [coverTransfer, FreeAbelianGroup.lift_apply_of]

#print axioms fiber_sum_shift
#print axioms coverTransfer_trace

end BurnsideRankTwo
