module

public import BurnsideRankTwo.ProjectedBoundaryExactness

@[expose] public section

namespace BurnsideRankTwo

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem index_split_range_kernel (d : A →+ B) (U : AddSubgroup A) :
    U.index=(U.map d).relIndex d.range*(U ⊓ d.ker).relIndex d.ker := by
  have htop : (⊤ : AddSubgroup A).map d=d.range := by rw [AddSubgroup.map_top]
  rw [← htop,AddSubgroup.relIndex_map_map,top_sup_eq,AddSubgroup.relIndex_top_right]
  exact split_index U d.ker

theorem primitive_boundary_index_comparison (U : AddSubgroup B)
    (d : (B×B) →+ B) (hDle : (U.prod U).map d≤U) (hU : U.index≠0) :
    ((U.prod U) ⊓ d.ker).relIndex d.ker * ((U.prod U).map d).relIndex U =
      U.index*d.range.index := by
  let W := U.prod U
  let D := W.map d
  let G := (W ⊓ d.ker).relIndex d.ker
  let a := D.relIndex U
  let b := D.relIndex d.range
  have h1 : G*b=U.index*U.index := by
    have h := index_split_range_kernel d W
    rw [show W.index=U.index*U.index by simp [W]] at h
    change U.index*U.index=b*G at h
    rw [h,mul_comm]
  have h2 : b*d.range.index=a*U.index := by
    dsimp [a,b]
    rw [AddSubgroup.relIndex_mul_index (W.map_le_range d),
      AddSubgroup.relIndex_mul_index hDle]
  change G*a=U.index*d.range.index
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hU)
  calc
    U.index*(G*a)=G*(a*U.index) := by ring
    _=G*(b*d.range.index) := by rw [h2]
    _=(G*b)*d.range.index := by ring
    _=U.index*(U.index*d.range.index) := by rw [h1]; ring

theorem primitive_relation_quotient_comparison (U I : AddSubgroup B)
    (d : (B×B) →+ B) (S : AddSubgroup (B×B))
    (hDle : (U.prod U).map d≤U) (hU : U.index≠0)
    (hI : I≤U) (hS : S≤(U.prod U) ⊓ d.ker)
    (hscale : S.relIndex d.ker=I.index)
    (p P : ℕ) (hp : p≠0) (hP : 2≤P)
    (ha : ((U.prod U).map d).relIndex U=p^2)
    (hb : d.range.index=p^P) :
    I.relIndex U=S.relIndex ((U.prod U) ⊓ d.ker)*p^(P-2) := by
  let W := (U.prod U) ⊓ d.ker
  let G := W.relIndex d.ker
  let sc := I.relIndex U
  let gr := S.relIndex W
  have h1 := primitive_boundary_index_comparison U d hDle hU
  rw [ha,hb] at h1
  change G*p^2=U.index*p^P at h1
  have he : p^P=p^2*p^(P-2) := by
    rw [← pow_add]
    congr 1
    omega
  have h2 : G=U.index*p^(P-2) := by
    rw [he] at h1
    apply Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.pos_of_ne_zero hp) 2)
    calc
      G*p^2=U.index*(p^2*p^(P-2)) := h1
      _=(U.index*p^(P-2))*p^2 := by ring
  have h3 : gr*G=sc*U.index := by
    dsimp [gr,G,sc]
    rw [AddSubgroup.relIndex_mul_relIndex S W d.ker hS inf_le_right,hscale,
      AddSubgroup.relIndex_mul_index hI]
  change sc=gr*p^(P-2)
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hU)
  calc
    sc*U.index=gr*G := h3.symm
    _=gr*(U.index*p^(P-2)) := by rw [h2]
    _=(gr*p^(P-2))*U.index := by ring

theorem primitive_graph_exponent (U I : AddSubgroup B)
    (d : (B×B) →+ B) (S : AddSubgroup (B×B))
    (hDle : (U.prod U).map d≤U) (hU : U.index≠0)
    (hI : I≤U) (hS : S≤(U.prod U) ⊓ d.ker)
    (hscale : S.relIndex d.ker=I.index)
    (p P T : ℕ) (hp : p.Prime) (hP : 2≤P)
    (ha : ((U.prod U).map d).relIndex U=p^2)
    (hb : d.range.index=p^P) (hscalar : I.relIndex U=p^T) :
    P-2≤T ∧ S.relIndex ((U.prod U) ⊓ d.ker)=p^(T-(P-2)) := by
  have h := primitive_relation_quotient_comparison U I d S hDle hU hI hS hscale
    p P hp.ne_zero hP ha hb
  rw [hscalar] at h
  have hdvd : p^(P-2) ∣ p^T := ⟨_,by rw [h,mul_comm]⟩
  have hle : P-2≤T := (Nat.pow_le_pow_iff_right hp.two_le).mp (Nat.le_of_dvd (pow_pos hp.pos T) hdvd)
  refine ⟨hle,?_⟩
  apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _)
  rw [← h, ← pow_add]
  congr 1
  omega

#print axioms primitive_boundary_index_comparison
#print axioms primitive_relation_quotient_comparison
#print axioms primitive_graph_exponent

end BurnsideRankTwo
