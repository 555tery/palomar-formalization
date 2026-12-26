module

public import Mathlib.GroupTheory.Index

@[expose] public section

namespace BurnsideRankTwo
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem index_eq_of_equiv_map (e : A ≃+ B) (I : AddSubgroup A) (J : AddSubgroup B)
    (h : I.map e.toAddMonoidHom = J) : I.index = J.index := by
  have hi : (I.map e.toAddMonoidHom).index = I.index := AddSubgroup.index_map_equiv I e
  rw [← hi,h]

end BurnsideRankTwo
