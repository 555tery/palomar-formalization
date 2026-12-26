module

public import BurnsideRankTwo.PrimeAugmentation
public import BurnsideRankTwo.PrimeIndex
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem relative_index_map_of_absorbed_kernel (q : A →+ B)
    (S J : AddSubgroup A) (hSJ : S ≤ J)
    (hker : J ⊓ q.ker ≤ S) :
    S.relIndex J = (S.map q).relIndex (J.map q) := by
  let qJ : J →+ B := q.comp J.subtype
  let SJ := S.subgroupOf J
  have hk : qJ.ker ≤ SJ := by
    intro x hx
    exact hker ⟨x.property,hx⟩
  have he := boundary_index_split qJ SJ
  rw [inf_eq_right.mpr hk,AddSubgroup.relIndex_self,mul_one] at he
  have hmap : SJ.map qJ = S.map q := by
    ext b
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.val,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hSJ hx⟩,hx,rfl⟩
  have hrange : qJ.range = J.map q := by
    ext b
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  rw [hmap,hrange] at he
  exact he

variable (p : ℕ) [Fact p.Prime]

theorem primeIntBoundaryLattice_le_aug : primeIntBoundaryLattice p ≤ (primeIntTotal p).ker := by
  rintro _ ⟨f,_,rfl⟩
  exact primeIntBoundary_total p f

theorem primeBoundary_absorb_ker :
    (primeIntTotal p).ker ⊓ (primeReduction p).ker ≤ primeIntBoundaryLattice p := by
  intro f hf
  have hex (v : ZMod p × ZMod p) : ∃ t : ℤ, f v = (p : ℤ)*t :=
    (CharP.intCast_eq_zero_iff (ZMod p) p _).mp (congrFun hf.2 v)
  choose g hg using hex
  have he : f = (p : ℤ) • g := by
    funext v
    simpa [Pi.smul_apply,zsmul_eq_mul] using hg v
  have hz : primeIntTotal p f = 0 := hf.1
  rw [he,map_zsmul,zsmul_eq_mul,mul_eq_zero] at hz
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hgz : g ∈ (primeIntTotal p).ker := hz.resolve_left hp0
  rw [he]
  exact primeBoundaryMultiple_mem p hgz

theorem primeReduction_shiftDiff (a : ZMod p × ZMod p) (f : (ZMod p × ZMod p) → ℤ) :
    primeReduction p (primeIntShiftDiff p a f) = primeShiftDiff p a (primeReduction p f) := by
  funext v
  change ((f (v+a)-f v : ℤ) : ZMod p) = (f (v+a) : ZMod p)-(f v : ZMod p)
  rw [Int.cast_sub]

theorem primeReduction_boundaryLattice :
    (primeIntBoundaryLattice p).map (primeReduction p) = (degreeSpan p (p-2)).toAddSubgroup := by
  rw [← prime_boundary_span_degree p (Fact.out : p.Prime).two_le,
    ← primeLineSpan_eq_degreeSpan p]
  ext f
  constructor
  · rintro ⟨_,⟨⟨g,h⟩,hmem,rfl⟩,rfl⟩
    have hg : primeReduction p g ∈ primeLineSpan p := by
      rw [primeLineSpan_eq_reducedLattice]
      exact ⟨g,hmem.1,rfl⟩
    have hh : primeReduction p h ∈ primeLineSpan p := by
      rw [primeLineSpan_eq_reducedLattice]
      exact ⟨h,hmem.2,rfl⟩
    change primeReduction p (primeIntShiftDiff p (1,0) g + primeIntShiftDiff p (0,1) h) ∈ _
    rw [map_add,primeReduction_shiftDiff,primeReduction_shiftDiff]
    exact Submodule.mem_sup.mpr ⟨_,⟨_,hg,rfl⟩,_,⟨_,hh,rfl⟩,rfl⟩
  · intro hf
    obtain ⟨_,⟨g,hg,rfl⟩,_,⟨h,hh,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hf
    rw [primeLineSpan_eq_reducedLattice] at hg hh
    obtain ⟨u,hu,rfl⟩ := hg
    obtain ⟨v,hv,rfl⟩ := hh
    refine ⟨primeIntBoundary p (u,v),⟨(u,v),⟨hu,hv⟩,rfl⟩,?_⟩
    change primeReduction p (primeIntShiftDiff p (1,0) u + primeIntShiftDiff p (0,1) v) = _
    rw [map_add,primeReduction_shiftDiff,primeReduction_shiftDiff]

def smallTriangleMonomial (n : ℕ) (hn : n ≤ p) (ij : TriangleIndex n) :
    (ZMod p × ZMod p) → ZMod p :=
  rawMonomial p ij.val.1.val ij.val.2.val

theorem smallTriangleMonomial_independent (n : ℕ) (hn : n ≤ p) :
    LinearIndependent (ZMod p) (smallTriangleMonomial p n hn) := by
  let e : TriangleIndex n → (Fin p × Fin p) :=
    fun ij => (Fin.castLE hn ij.val.1,Fin.castLE hn ij.val.2)
  have he : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.ext (congrArg (fun z : Fin p × Fin p => z.1.val) h)
    · exact Fin.ext (congrArg (fun z : Fin p × Fin p => z.2.val) h)
  exact (rectangleMonomial_independent p).comp e he

theorem degreeSpan_smallTriangle (n : ℕ) (hn : n ≤ p) (hn0 : 0 < n) :
    degreeSpan p (n-1) = Submodule.span (ZMod p) (Set.range (smallTriangleMonomial p n hn)) := by
  apply le_antisymm
  · rw [degreeSpan,Submodule.span_le]
    rintro _ ⟨i,j,hij,rfl⟩
    exact Submodule.subset_span ⟨⟨(⟨i,by omega⟩,⟨j,by omega⟩),by omega⟩,rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨ij,rfl⟩
    exact rawMonomial_mem p (by have := ij.property; omega)

theorem boundaryDegree_finrank :
    Module.finrank (ZMod p) (degreeSpan p (p-2)) = p*(p-1)/2 := by
  have hp := (Fact.out : p.Prime).two_le
  rw [show p-2=(p-1)-1 by omega,degreeSpan_smallTriangle p (p-1) (by omega) (by omega)]
  rw [finrank_span_eq_card (smallTriangleMonomial_independent p _ _)]
  have he := triangle_card_twice (p-1)
  rw [show p-1+1=p by omega,mul_comm (p-1) p] at he
  omega

theorem primeTotal_ker_index :
    (primeTotal p).ker.toAddSubgroup.index = p := by
  change (primeTotal p).toAddMonoidHom.ker.index = p
  rw [AddSubgroup.index_ker,(primeTotal p).toAddMonoidHom.range_eq_top_of_surjective (primeTotal_surjective p),
    AddSubgroup.card_top,Nat.card_eq_fintype_card,ZMod.card]

theorem boundaryDegree_index :
    (degreeSpan p (p-2)).toAddSubgroup.index = p^(p*p-p*(p-1)/2) := by
  change Nat.card (((ZMod p × ZMod p) → ZMod p) ⧸ degreeSpan p (p-2)) = _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank, ZMod.card]
  congr 1
  have h := Submodule.finrank_quotient_add_finrank (degreeSpan p (p-2))
  rw [boundaryDegree_finrank,Module.finrank_fintype_fun_eq_card,Fintype.card_prod,ZMod.card] at h
  omega

theorem primeBoundary_index :
    (primeIntBoundaryLattice p).relIndex (primeIntTotal p).ker = p^(p*p-1-p*(p-1)/2) := by
  rw [relative_index_map_of_absorbed_kernel (primeReduction p) _ _
    (primeIntBoundaryLattice_le_aug p) (primeBoundary_absorb_ker p),
    primeReduction_boundaryLattice,primeReduction_aug_map]
  have hm := AddSubgroup.relIndex_mul_index (primeBoundaryDegree_le_aug p)
  change (degreeSpan p (p-2)).toAddSubgroup.relIndex (primeTotal p).ker.toAddSubgroup *
    (primeTotal p).ker.toAddSubgroup.index = (degreeSpan p (p-2)).toAddSubgroup.index at hm
  rw [primeTotal_ker_index,boundaryDegree_index] at hm
  have he : p*p-p*(p-1)/2 = (p*p-1-p*(p-1)/2)+1 := by
    have hp := (Fact.out : p.Prime).two_le
    have h := prime_graph_exponents p hp
    have hn : 1 ≤ p*p := by nlinarith
    have hb : p*(p-1) ≤ p*p := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    omega
  rw [he,pow_succ] at hm
  exact Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos hm

#print axioms primeBoundary_index

end BurnsideRankTwo
