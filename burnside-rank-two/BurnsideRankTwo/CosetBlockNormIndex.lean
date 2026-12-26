module

public import BurnsideRankTwo.WeightedNormLattice

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Finite A] [Finite B] [Finite C]

def embeddedNormFamily (j : A →+ B) (S : Set (AddSubgroup A)) :
    Set (AddSubgroup B) :=
  {H | ∃ K ∈ S, H = K.map j}

theorem image_in_kernel (q : B →+ C) (j : A →+ B) (hJ : j.range = q.ker) (a : A) :
    q (j a) = 0 := by
  change j a ∈ q.ker
  rw [← hJ]
  exact ⟨a,rfl⟩

theorem normCosetBlock_bijective (q : B →+ C) (j : A →+ B)
    (hj : Function.Injective j) (hJ : j.range = q.ker)
    (s : C → B) (hs : ∀ c, q (s c) = c) :
    Function.Bijective (fun z : C × A => s z.1 + j z.2) := by
  constructor
  · intro x y he
    have hc := congrArg q he
    simp only [map_add,hs,image_in_kernel q j hJ,add_zero] at hc
    apply Prod.ext hc
    apply hj
    change s x.1+j x.2 = s y.1+j y.2 at he
    rw [hc] at he
    exact add_left_cancel he
  · intro b
    have h : b-s (q b) ∈ j.range := by
      rw [hJ]
      change q (b-s (q b)) = 0
      rw [map_sub,hs,sub_self]
    obtain ⟨a,ha⟩ := h
    refine ⟨(q b,a),?_⟩
    change s (q b) + j a = b
    rw [ha]
    abel

noncomputable def normCosetBlockEquiv (q : B →+ C) (j : A →+ B)
    (hj : Function.Injective j) (hJ : j.range = q.ker)
    (s : C → B) (hs : ∀ c, q (s c) = c) : C × A ≃ B :=
  Equiv.ofBijective _ (normCosetBlock_bijective q j hj hJ s hs)

noncomputable def normArrayBlocks (q : B →+ C) (j : A →+ B)
    (hj : Function.Injective j) (hJ : j.range = q.ker)
    (s : C → B) (hs : ∀ c, q (s c) = c) : (B → ℤ) ≃+ (C → A → ℤ) :=
  let e := normCosetBlockEquiv q j hj hJ s hs
  { toFun := fun f c a => f (e (c,a))
    invFun := fun f b => f (e.symm b).1 (e.symm b).2
    left_inv := fun f => funext fun b => by
      change f (e ((e.symm b).1,(e.symm b).2)) = f b
      rw [Prod.eta,e.apply_symm_apply]
    right_inv := fun f => funext fun c => funext fun a => by
      change f (e.symm (e (c,a))).1 (e.symm (e (c,a))).2 = f c a
      rw [e.symm_apply_apply]
    map_add' := fun _ _ => rfl }

theorem weightedNorm_map_at_image (n : ℕ) (j : A →+ B) (hj : Function.Injective j)
    (K : AddSubgroup A) (a : A) :
    weightedNorm n (K.map j) (j a) = weightedNorm n K a := by
  classical
  have hc : Nat.card (K.map j) = Nat.card K :=
    (Nat.card_congr (K.equivMapOfInjective j hj).toEquiv).symm
  have hm : j a ∈ K.map j ↔ a ∈ K := by
    constructor
    · rintro ⟨x,hx,he⟩
      exact hj he ▸ hx
    · intro ha
      exact ⟨a,ha,rfl⟩
  simp only [weightedNorm,Pi.smul_apply,hc,subgroupIndicator,hm]

theorem weightedNorm_map_eq_zero_off_image (n : ℕ) (q : B →+ C) (j : A →+ B)
    (hJ : j.range = q.ker) (K : AddSubgroup A) (b : B) (hb : q b ≠ 0) :
    weightedNorm n (K.map j) b = 0 := by
  classical
  have hnot : b ∉ K.map j := by
    rintro ⟨a,ha,rfl⟩
    exact hb (image_in_kernel q j hJ a)
  simp [weightedNorm,subgroupIndicator,hnot]

theorem embedded_generator_blocks_mem (q : B →+ C) (j : A →+ B)
    (hj : Function.Injective j) (hJ : j.range = q.ker)
    (s : C → B) (hs : ∀ c, q (s c) = c)
    (n : ℕ) (S : Set (AddSubgroup A)) (K : AddSubgroup A) (hK : K ∈ S)
    (b : B) (c : C) :
    normArrayBlocks q j hj hJ s hs (translateArray b (weightedNorm n (K.map j))) c ∈
      weightedNormLattice n S := by
  by_cases hc : c + q b = 0
  · have h : s c + b ∈ j.range := by
      rw [hJ]
      change q (s c+b) = 0
      rw [map_add,hs,hc]
    obtain ⟨r,hr⟩ := h
    have he : normArrayBlocks q j hj hJ s hs (translateArray b (weightedNorm n (K.map j))) c =
        translateArray r (weightedNorm n K) := by
      funext a
      change weightedNorm n (K.map j) (s c+j a+b) = weightedNorm n K (a+r)
      have hh : s c+j a+b = j (a+r) := by rw [map_add,hr]; abel
      rw [hh,weightedNorm_map_at_image n j hj]
    rw [he]
    exact weightedNormLattice_gen n S K hK r
  · have he : normArrayBlocks q j hj hJ s hs (translateArray b (weightedNorm n (K.map j))) c = 0 := by
      funext a
      change weightedNorm n (K.map j) (s c+j a+b) = 0
      apply weightedNorm_map_eq_zero_off_image n q j hJ
      simpa only [map_add,hs,image_in_kernel q j hJ,add_zero] using hc
    rw [he]
    exact (weightedNormLattice n S).zero_mem

noncomputable def blockSingle (c : C) (f : A → ℤ) : C → A → ℤ := by
  classical
  exact fun d => if d = c then f else 0

theorem embedded_generator_single_block (q : B →+ C) (j : A →+ B)
    (hj : Function.Injective j) (hJ : j.range = q.ker)
    (s : C → B) (hs : ∀ c, q (s c) = c)
    (n : ℕ) (K : AddSubgroup A) (b : A) (c : C) :
    normArrayBlocks q j hj hJ s hs
        (translateArray (j b - s c) (weightedNorm n (K.map j))) =
      blockSingle c (translateArray b (weightedNorm n K)) := by
  classical
  funext d a
  change weightedNorm n (K.map j) (s d+j a+(j b-s c)) =
    (if d=c then translateArray b (weightedNorm n K) else 0) a
  by_cases hd : d=c
  · subst d
    rw [if_pos rfl]
    have he : s c+j a+(j b-s c) = j (a+b) := by rw [map_add]; abel
    rw [he,weightedNorm_map_at_image n j hj]
    rfl
  · rw [if_neg hd]
    apply weightedNorm_map_eq_zero_off_image n q j hJ
    intro h
    apply hd
    apply sub_eq_zero.mp
    have he : q (s d + j a + (j b-s c)) = d-c := by
      rw [map_add,map_add,map_sub,hs d,hs c,image_in_kernel q j hJ a,
        image_in_kernel q j hJ b] <;> abel
    exact he ▸ h

theorem embedded_norm_lattice_blocks (q : B →+ C) (j : A →+ B)
    (hj : Function.Injective j) (hJ : j.range = q.ker)
    (s : C → B) (hs : ∀ c, q (s c) = c) [Fintype C]
    (n : ℕ) (S : Set (AddSubgroup A)) :
    (weightedNormLattice n (embeddedNormFamily j S)).map
        (normArrayBlocks q j hj hJ s hs).toAddMonoidHom =
      AddSubgroup.pi Set.univ (fun _ : C => weightedNormLattice n S) := by
  classical
  let e := normArrayBlocks q j hj hJ s hs
  let L := (weightedNormLattice n (embeddedNormFamily j S)).map e.toAddMonoidHom
  change L = _
  apply le_antisymm
  · change (weightedNormLattice n (embeddedNormFamily j S)).map e.toAddMonoidHom ≤ _
    rw [AddSubgroup.map_le_iff_le_comap,weightedNormLattice,AddSubgroup.closure_le]
    rintro f ⟨H,⟨K,hK,rfl⟩,b,rfl⟩
    intro c _
    exact embedded_generator_blocks_mem q j hj hJ s hs n S K hK b c
  · intro g hg
    have hsingle (c : C) (f : A → ℤ) (hf : f ∈ weightedNormLattice n S) :
        blockSingle c f ∈ L := by
      refine AddSubgroup.closure_induction (fun x hx => ?_) ?_ ?_ ?_ hf
      · obtain ⟨K,hK,b,rfl⟩ := hx
        refine ⟨translateArray (j b-s c) (weightedNorm n (K.map j)), ?_, ?_⟩
        · exact weightedNormLattice_gen n (embeddedNormFamily j S) (K.map j) ⟨K,hK,rfl⟩ _
        · exact embedded_generator_single_block q j hj hJ s hs n K b c
      · have he : blockSingle c (0 : A → ℤ) = 0 := by funext d; simp [blockSingle]
        rw [he]
        exact L.zero_mem
      · intro x y _ _ hx hy
        have he : blockSingle c (x+y) = blockSingle c x + blockSingle c y := by
          funext d; by_cases hd : d=c <;> simp [blockSingle,hd]
        rw [he]
        exact L.add_mem hx hy
      · intro x _ hx
        have he : blockSingle c (-x) = -blockSingle c x := by
          funext d; by_cases hd : d=c <;> simp [blockSingle,hd]
        rw [he]
        exact L.neg_mem hx
    have he : g = ∑ c : C, blockSingle c (g c) := by
      funext d a
      simp only [Finset.sum_apply,blockSingle]
      rw [Finset.sum_eq_single d]
      · simp
      · intro c _ hc
        simp [Ne.symm hc]
      · simp
    rw [he]
    exact L.sum_mem fun c _ => hsingle c (g c) (hg c (Set.mem_univ c))

theorem embedded_norm_lattice_index (q : B →+ C) (j : A →+ B)
    (hj : Function.Injective j) (hJ : j.range = q.ker)
    (s : C → B) (hs : ∀ c, q (s c) = c) [Fintype C]
    (n : ℕ) (S : Set (AddSubgroup A)) :
    (weightedNormLattice n (embeddedNormFamily j S)).index =
      (weightedNormLattice n S).index ^ Nat.card C := by
  rw [← AddSubgroup.index_map_equiv _ (normArrayBlocks q j hj hJ s hs)]
  change ((weightedNormLattice n (embeddedNormFamily j S)).map
    (normArrayBlocks q j hj hJ s hs).toAddMonoidHom).index =
      (weightedNormLattice n S).index ^ Nat.card C
  rw [embedded_norm_lattice_blocks q j hj hJ s hs n S,AddSubgroup.index_pi,Nat.card_eq_fintype_card]
  simp

end BurnsideRankTwo
