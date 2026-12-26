module

public import BurnsideRankTwo.LatticeIndex
public import Mathlib

@[expose] public section

namespace BurnsideRankTwo

variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]

theorem sup_inf_of_le (S L K : AddSubgroup E) (hSL : S ≤ L) :
    (S ⊔ K) ⊓ L = S ⊔ (L ⊓ K) := by
  ext x
  constructor
  · intro hx
    obtain ⟨s,hs,k,hk,rfl⟩ := AddSubgroup.mem_sup.mp hx.1
    have hL : k ∈ L := by
      have hh := L.sub_mem hx.2 (hSL hs)
      have he : s+k-s = k := by abel
      rwa [he] at hh
    exact AddSubgroup.mem_sup.mpr ⟨s,hs,k,⟨hL,hk⟩,rfl⟩
  · intro hx
    obtain ⟨s,hs,k,hk,rfl⟩ := AddSubgroup.mem_sup.mp hx
    exact ⟨AddSubgroup.mem_sup.mpr ⟨s,hs,k,hk.2,rfl⟩,L.add_mem (hSL hs) hk.1⟩

theorem relative_projection_index (f : E →+ F) (S L : AddSubgroup E) (hSL : S ≤ L) :
    S.relIndex L =
      (S.map f).relIndex (L.map f) * (S ⊓ f.ker).relIndex (L ⊓ f.ker) := by
  let T := S ⊔ (L ⊓ f.ker)
  have hST : S ≤ T := le_sup_left
  have hTL : T ≤ L := sup_le hSL inf_le_left
  have htop : (S.map f).relIndex (L.map f) = T.relIndex L := by
    rw [← AddSubgroup.relIndex_comap (S.map f) f L, AddSubgroup.comap_map_eq]
    rw [← AddSubgroup.inf_relIndex_right, sup_inf_of_le S L f.ker hSL]
  have hker : S.relIndex T = (S ⊓ f.ker).relIndex (L ⊓ f.ker) := by
    rw [show T = S ⊔ (L ⊓ f.ker) from rfl, AddSubgroup.relIndex_sup_left,
      ← AddSubgroup.inf_relIndex_right]
    congr 1
    apply le_antisymm
    · exact le_inf inf_le_left (inf_le_right.trans inf_le_right)
    · exact le_inf inf_le_left (le_inf (inf_le_left.trans hSL) inf_le_right)
  rw [htop, ← hker, mul_comm]
  exact (AddSubgroup.relIndex_mul_relIndex S T L hST hTL).symm

theorem subgroup_eq_of_image_and_periodic (f : E →+ F) (S U : AddSubgroup E)
    (hSU : S ≤ U) (himage : S.map f = U.map f)
    (hperiodic : U ⊓ f.ker ≤ S) : S = U := by
  apply le_antisymm hSU
  intro u hu
  have hmem : f u ∈ S.map f := himage.symm ▸ ⟨u,hu,rfl⟩
  obtain ⟨s,hs,he⟩ := hmem
  have hdiff : u-s ∈ U ⊓ f.ker :=
    ⟨U.sub_mem hu (hSU hs), by change f (u-s) = 0; rw [map_sub,he,sub_self]⟩
  have hh := S.add_mem (hperiodic hdiff) hs
  simpa using hh

theorem two_step_defect_vanishing (P : ℕ → Prop)
    (h0 : P 0) (h1 : P 1) (hstep : ∀ k, P k → P (k+2)) :
    ∀ k, P k := by
  have hpair : ∀ k, P k ∧ P (k+1) := by
    intro k
    induction k with
    | zero => exact ⟨h0,h1⟩
    | succ k ih => exact ⟨ih.2,hstep k ih.1⟩
  exact fun k => (hpair k).1

end BurnsideRankTwo
