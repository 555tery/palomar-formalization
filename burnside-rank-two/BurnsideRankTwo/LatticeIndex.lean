module

public import Mathlib.GroupTheory.Index

@[expose] public section

namespace BurnsideRankTwo

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem split_index (S K : AddSubgroup A) :
    S.index = (S ⊔ K).index * (S ⊓ K).relIndex K := by
  calc
    S.index = S.relIndex (S ⊔ K) * (S ⊔ K).index :=
      (AddSubgroup.relIndex_mul_index (show S ≤ S ⊔ K from le_sup_left)).symm
    _ = (S ⊔ K).index * (S ⊓ K).relIndex K := by
      rw [AddSubgroup.relIndex_sup_left, AddSubgroup.inf_relIndex_right, mul_comm]

theorem projection_index (f : A →+ B) (hf : Function.Surjective f)
    (S : AddSubgroup A) :
    S.index = (S.map f).index * (S ⊓ f.ker).relIndex f.ker := by
  rw [split_index S f.ker, AddSubgroup.index_map, f.range_eq_top_of_surjective hf,
    AddSubgroup.index_top, mul_one]

theorem projection_index_pow (f : A →+ B) (hf : Function.Surjective f)
    (S : AddSubgroup A) (p a b : ℕ)
    (htop : (S.map f).index = p ^ a)
    (hker : (S ⊓ f.ker).relIndex f.ker = p ^ b) :
    S.index = p ^ (a + b) := by
  rw [projection_index f hf, htop, hker, pow_add]

end BurnsideRankTwo
