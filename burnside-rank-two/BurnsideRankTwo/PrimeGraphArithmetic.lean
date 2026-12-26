module

public import BurnsideRankTwo.LatticeIndex
public import Mathlib

@[expose] public section

namespace BurnsideRankTwo

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem boundary_index_split (f : A →+ B) (S : AddSubgroup A) :
    S.index = (S.map f).relIndex f.range * (S ⊓ f.ker).relIndex f.ker := by
  rw [← AddSubgroup.map_top, AddSubgroup.relIndex_map_map, top_sup_eq,
    AddSubgroup.relIndex_top_right]
  exact split_index S f.ker

theorem graph_index_from_scalar_boundary
    (f : (A × A) →+ B) (I : AddSubgroup A) (C : AddSubgroup (A × A))
    (p a b c : ℕ) (hp : 0 < p)
    (hI : I.index = p^a)
    (hboundary : ((I.prod I).map f).relIndex f.range = p^b)
    (hdefect : C = (I.prod I) ⊓ f.ker)
    (harith : a+a=b+c) :
    C.relIndex f.ker = p^c := by
  have he := boundary_index_split f (I.prod I)
  rw [AddSubgroup.index_prod,hI,hboundary,← hdefect,← pow_add,harith,pow_add] at he
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp _) he.symm

theorem prime_graph_exponents (p : ℕ) (hp : 2 ≤ p) :
    (p*(p-1)/2)+(p*(p-1)/2) =
      (p*p-1-(p*(p-1)/2)) + ((p-1)*(p-2)/2) := by
  have hd1 := Nat.two_dvd_mul_sub_one p
  have hd2 := Nat.two_dvd_mul_sub_one (p-1)
  have he1 : 2*(p*(p-1)/2) = p*(p-1) := by omega
  have he2 : 2*((p-1)*(p-2)/2) = (p-1)*(p-2) := by
    rw [show p-2=p-1-1 by omega]
    omega
  have he3 : (p-1)*(p-2)+3*p = p*p+2 := by
    have h1 : p-1+1=p := by omega
    have h2 : p-2+2=p := by omega
    nlinarith
  have he4 : p*(p-1)+p = p*p := by
    have h1 : p-1+1=p := by omega
    nlinarith
  have hpp : 1 ≤ p*p := by nlinarith
  omega

theorem prime_graph_index_from_boundary
    (f : (A × A) →+ B) (I : AddSubgroup A) (C : AddSubgroup (A × A))
    (p : ℕ) (hp : 2 ≤ p)
    (hI : I.index = p^(p*(p-1)/2))
    (hboundary : ((I.prod I).map f).relIndex f.range = p^(p*p-1-p*(p-1)/2))
    (hdefect : C = (I.prod I) ⊓ f.ker) :
    C.relIndex f.ker = p^((p-1)*(p-2)/2) := by
  exact graph_index_from_scalar_boundary f I C p _ _ _ (by omega)
    hI hboundary hdefect (prime_graph_exponents p hp)

#print axioms prime_graph_index_from_boundary

end BurnsideRankTwo
