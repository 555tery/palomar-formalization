module

public import Mathlib

@[expose] public section

namespace BurnsideRankTwo

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- Relation splitting after integral graph contraction. The power lattice
P need not itself split: it is enough that its extra coordinates lie in
the coefficient ideal IB and that its coarse projection, together with
the lower norm-cycle lattice IA, equals the lower relations Q. -/
theorem graph_relation_split (P : AddSubgroup (A × B)) (IA Q : AddSubgroup A)
    (IB : AddSubgroup B)
    (hExtra : ∀ x ∈ P, x.2 ∈ IB)
    (hCoarse : P.map (AddMonoidHom.fst A B) ⊔ IA = Q) :
    P ⊔ IA.prod IB = Q.prod IB := by
  apply le_antisymm
  · apply sup_le
    · intro x hx
      constructor
      · rw [← hCoarse]
        exact (show P.map (AddMonoidHom.fst A B) ≤ P.map (AddMonoidHom.fst A B) ⊔ IA from le_sup_left) ⟨x,hx,rfl⟩
      · exact hExtra x hx
    · intro x hx
      constructor
      · rw [← hCoarse]
        exact (show IA ≤ P.map (AddMonoidHom.fst A B) ⊔ IA from le_sup_right) hx.1
      · exact hx.2
  · intro x hx
    have hc : x.1 ∈ P.map (AddMonoidHom.fst A B) ⊔ IA := hCoarse.symm ▸ hx.1
    obtain ⟨a,ha,c,hc,hac⟩ := AddSubgroup.mem_sup.mp hc
    obtain ⟨y,hy,hy1⟩ := ha
    have hr : (c,x.2-y.2) ∈ IA.prod IB := ⟨hc,IB.sub_mem hx.2 (hExtra y hy)⟩
    refine AddSubgroup.mem_sup.mpr ⟨y,hy,(c,x.2-y.2),hr,?_⟩
    apply Prod.ext
    · change y.1+c=x.1
      rw [show y.1=a from hy1,hac]
    · change y.2+(x.2-y.2)=x.2
      abel

theorem graph_relation_split_index (P : AddSubgroup (A × B)) (IA Q : AddSubgroup A)
    (IB : AddSubgroup B)
    (hExtra : ∀ x ∈ P, x.2 ∈ IB)
    (hCoarse : P.map (AddMonoidHom.fst A B) ⊔ IA = Q) :
    (P ⊔ IA.prod IB).index = Q.index * IB.index := by
  rw [graph_relation_split P IA Q IB hExtra hCoarse,AddSubgroup.index_prod]

theorem graph_relation_split_index_pow (P : AddSubgroup (A × B)) (IA Q : AddSubgroup A)
    (IB : AddSubgroup B)
    (hExtra : ∀ x ∈ P, x.2 ∈ IB)
    (hCoarse : P.map (AddMonoidHom.fst A B) ⊔ IA = Q)
    (p a b : ℕ) (ha : Q.index=p^a) (hb : IB.index=p^b) :
    (P ⊔ IA.prod IB).index = p^(a+b) := by
  rw [graph_relation_split_index P IA Q IB hExtra hCoarse,ha,hb,pow_add]

#print axioms graph_relation_split_index
end BurnsideRankTwo
