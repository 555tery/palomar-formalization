module

/-! Source: Aldo Roberto Pessolano (@PianothShaveck), https://github.com/PianothShaveck/MetabelianBurnsideOrders/blob/5b796565d6fd57460197cf26dd07de9510eb94dc/General.lean.
Apache-2.0. The proof is reused with attribution; the module import path is adapted where required. -/
public import Mathlib.Tactic.Abel
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Orders of solvable Burnside groups from finite integer matrices
Will Chen, https://mathoverflow.net/questions/485088
Credit: @PianothShaveck

An exact recurrence (not a closed form). Given the marked group H at
level m, construct an integer row lattice with d |H| columns. Multiply
the order of H by the index of the row lattice (equivalently the
product of the Smith factors). For m = 1 the input is just the
abelian group (Z/n)^d, so in particular this addresses B(2,n,2)
for every positive n. For later steps one needs the preceding marked
group, not just its order.

The free Burnside group is the free group modulo all nth powers.
H is its quotient by the mth derived subgroup. Choose any section
by words sending 1 to 1, e.g. paths in a rooted spanning tree.
The construction is the Reidemeister-Schreier method with a finite
compression of the power rows. See YCor's comment on the metabelian case.
-/
namespace OMA.S_mo_485088
noncomputable section

abbrev Words (d : ℕ) := FreeGroup (Fin d)

def powers (d n : ℕ) : Subgroup (Words d) :=
  Subgroup.normalClosure (Set.range fun w : Words d => w ^ n)

instance (d n : ℕ) : (powers d n).Normal := by unfold powers; infer_instance

abbrev B (d n : ℕ) := Words d ⧸ powers d n
abbrev H (d n m : ℕ) := B d n ⧸ Subgroup.derivedSeries (B d n) m

def proj (d n m : ℕ) : Words d →* H d n m :=
  (QuotientGroup.mk' _).comp (QuotientGroup.mk' _)

variable {D V : Type} [Group D] [AddCommGroup V] {d : ℕ}

/-- Rightward concatenation of walks, recording the displacement and
an additive voltage for every possible starting vertex. -/
structure Walk (D V : Type) where
  step : D
  cost : D → V

instance : Group (Walk D V) where
  one := ⟨1, fun _ => 0⟩
  mul x y := ⟨x.step * y.step, fun a => x.cost a + y.cost (a * x.step)⟩
  inv x := ⟨x.step⁻¹, fun a => -x.cost (a * x.step⁻¹)⟩
  mul_assoc x y z := by
    change Walk.mk ((x.step * y.step) * z.step)
      (fun a => x.cost a + y.cost (a * x.step) + z.cost (a * (x.step * y.step))) =
      Walk.mk (x.step * (y.step * z.step))
      (fun a => x.cost a + (y.cost (a * x.step) + z.cost (a * x.step * y.step)))
    simp only [mul_assoc, add_assoc]
  one_mul x := by
    change Walk.mk (1 * x.step) (fun a => 0 + x.cost (a * 1)) = x
    simp
  mul_one x := by
    change Walk.mk (x.step * 1) (fun a => x.cost a + 0) = x
    simp
  inv_mul_cancel x := by
    change Walk.mk (x.step⁻¹ * x.step)
      (fun a => -x.cost (a * x.step⁻¹) + x.cost (a * x.step⁻¹)) = Walk.mk 1 (fun _ => 0)
    simp

abbrev Edges (D : Type) (d : ℕ) := FreeAbelianGroup (D × Fin d)

def trace (p : Words d →* D) : Words d →* Walk D (Edges D d) :=
  FreeGroup.lift fun i => ⟨p (FreeGroup.of i), fun a => FreeAbelianGroup.of (a,i)⟩

def loop (p : Words d →* D) (s : D → Words d) (a : D) (i : Fin d) : Words d :=
  s a * FreeGroup.of i * (s (a * p (FreeGroup.of i)))⁻¹

/-- Three finite blocks of rows. First fix the section, then kill the
powers of its words at every start, then impose the translated norms
of fundamental loops. -/
def rows (p : Words d →* D) (s : D → Words d) (n : ℕ) : Set (Edges D d) :=
  Set.range (fun a => (trace p (s a)).cost 1) ∪
  Set.range (fun z : D × D => (trace p (s z.2 ^ n)).cost z.1) ∪
  Set.range (fun z : D × D × D × Fin d =>
    ∑ j ∈ Finset.range n, (trace p (loop p s z.2.2.1 z.2.2.2)).cost (z.1 * z.2.1 ^ j))

end
end OMA.S_mo_485088

-- Credit: @PianothShaveck
-- Source: https://mathoverflow.net/questions/485088 (Will Chen)
-- Crux: on words of fixed displacement g, the power voltage is affine
-- in the loop voltage, with linear part the translated g-norm.
-- A Schreier generating family therefore suffices for ALL power laws.

namespace OMA.S_mo_485088
noncomputable section
variable {D V : Type} [Group D] [AddCommGroup V] {d n m : ℕ}

abbrev bq (d n : ℕ) := QuotientGroup.mk' (powers d n)

lemma nth (x : B d n) : x ^ n = 1 := by
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (powers d n) x
  rw [← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
  exact Subgroup.subset_normalClosure ⟨w, rfl⟩

lemma mulOrder {G : Type} [Group G] (K : Subgroup G) [K.Normal] :
    ⁅K,K⁆.index = K.index * Nat.card (Group.Abelianization K) := by
  have he : ⁅K,K⁆.subgroupOf K = commutator K := by
    rw [← Subgroup.map_subtype_commutator]
    ext x
    change (x : G) ∈ (commutator K).map K.subtype ↔ _
    exact ⟨fun ⟨y, hy, e⟩ => (K.subtype_injective e) ▸ hy,
      fun h => ⟨x, h, rfl⟩⟩
  rw [← Subgroup.relIndex_mul_index (Subgroup.commutator_le_left K K),
    Subgroup.relIndex, he, mul_comm]
  rfl

section Calculus
variable (p : Words d →* D) (f : Edges D d →+ V)
lemma stepTrace (w : Words d) : (trace p w).step = p w := by
  let st : Walk D (Edges D d) →* D := ⟨⟨Walk.step, rfl⟩, fun _ _ => rfl⟩
  have eq : st.comp (trace p) = p := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply, trace, FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun eq w

def C (a : D) (w : Words d) := f ((trace p w).cost a)

lemma cmul (a : D) (u w : Words d) :
    C p f a (u*w) = C p f a u + C p f (a*p u) w := by
  unfold C
  rw [map_mul]
  change f ((trace p u).cost a + (trace p w).cost (a * (trace p u).step)) = _
  rw [map_add, stepTrace]

lemma cgen (a : D) (i : Fin d) :
    C p f a (FreeGroup.of i) = f (FreeAbelianGroup.of (a,i)) := by
  unfold C trace
  rw [FreeGroup.lift_apply_of]

lemma cone (a : D) : C p f a 1 = 0 := by
  unfold C
  rw [map_one]
  exact map_zero f

lemma cpow (a : D) (w : Words d) (k : ℕ) :
    C p f a (w^k) = ∑ j ∈ Finset.range k, C p f (a * p w ^ j) w := by
  induction k with
  | zero => simp [cone]
  | succ k ih => rw [pow_succ, cmul, ih, map_pow, Finset.sum_range_succ]

variable (s : D → Words d) (hs : ∀ a, p (s a) = a)
include hs in
lemma cloop (t a : D) (i : Fin d) :
    C p f t (loop p s a i) =
    C p f t (s a) + C p f (t*a) (FreeGroup.of i) - C p f t (s (a * p (FreeGroup.of i))) := by
  have e : loop p s a i * s (a * p (FreeGroup.of i)) = s a * FreeGroup.of i := by
    rw [loop, inv_mul_cancel_right]
  have h : p (loop p s a i) = 1 := by simp [loop, hs]
  apply eq_sub_of_add_eq
  have tc := congrArg (C p f t) e
  rw [cmul, cmul p f t (s a), h, mul_one, hs] at tc
  exact tc

-- A cocycle is determined by its values on edges.
lemma extend (T : D → Words d → V)
    (ht : ∀ a u w, T a (u*w) = T a u + T (a * p u) w)
    (hg : ∀ a i, T a (FreeGroup.of i) = 0) (w : Words d) (a : D) : T a w = 0 := by
  have one (b : D) : T b 1 = 0 := by
    have h := ht b 1 1
    rw [one_mul, map_one, mul_one] at h
    exact (add_left_cancel (h.symm.trans (add_zero _).symm))
  induction w using FreeGroup.induction_on generalizing a with
  | one => exact one a
  | of i => exact hg a i
  | inv_of i ih =>
    have h := ht a (FreeGroup.of i)⁻¹ (FreeGroup.of i)
    rw [inv_mul_cancel, one, ih, add_zero] at h
    exact h.symm
  | mul u v hu hv => rw [ht, hu, hv, add_zero]

end Calculus

section Compression
variable (p : Words d →* D) (s : D → Words d) (hs : ∀ a, p (s a) = a)
  (f : Edges D d →+ V)

include hs in
lemma test (k : ℕ) :
    AddSubgroup.closure (rows p s k) ≤ f.ker ↔
      (∀ a, C p f 1 (s a) = 0) ∧ (∀ t w, C p f t (w^k) = 0) := by
  rw [AddSubgroup.closure_le]
  constructor
  · intro h
    refine ⟨fun a => h (Or.inl (Or.inl ⟨a,rfl⟩)), ?_⟩
    intro t w
    let g := p w
    let L := fun (b : D) (v : Words d) =>
      ∑ j ∈ Finset.range k, C p f (t * g^j * b) v
    have lm (b : D) (u v : Words d) :
        L b (u*v) = L b u + L (b * p u) v := by
      simp only [L, cmul, mul_assoc, Finset.sum_add_distrib]
    have lc (b : D) (i : Fin d) : L 1 (loop p s b i) = 0 := by
      have hh : f (∑ j ∈ Finset.range k, (trace p (loop p s b i)).cost (t*g^j)) = 0 :=
        h (Or.inr ⟨(t,g,b,i),rfl⟩)
      simpa only [L, mul_one, C, map_sum] using hh
    let T := fun (b : D) (v : Words d) => L 1 (s b) + L b v - L 1 (s (b*p v))
    have ht (b : D) (u v : Words d) :
        T b (u*v) = T b u + T (b*p u) v := by
      simp only [T, lm, map_mul, mul_assoc]
      abel
    have hg (b : D) (i : Fin d) : T b (FreeGroup.of i) = 0 := by
      have eq := lc b i
      simp only [L, cloop p f s hs, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, mul_one] at eq
      simpa only [T, L, mul_one] using eq
    have z := extend p T ht hg w 1
    have e : L 1 (s g) = 0 := by
      have q : C p f t (s g ^ k) = 0 := h (Or.inl (Or.inr ⟨(t,g),rfl⟩))
      rw [cpow, hs] at q
      simpa only [L, mul_one] using q
    have u : L 1 (s 1) = 0 := by
      have sp : p (s 1) = 1 := hs 1
      have b := extend p T ht hg (s 1) 1
      simp only [T, sp, mul_one, add_sub_cancel_left] at b
      exact b
    change L 1 (s 1) + L 1 w - L 1 (s (1*g)) = 0 at z
    rw [one_mul, u, e, zero_add, sub_zero] at z
    rw [cpow]
    simpa only [L, g, mul_one] using z
  · rintro ⟨a,b⟩ _ ((⟨u,rfl⟩|⟨⟨t,g⟩,rfl⟩)|⟨⟨t,g,c,i⟩,rfl⟩)
    · exact a u
    · exact b t (s g)
    · let u := loop p s c i
      have eu : p u = 1 := by simp [u, loop, hs]
      have h := b t (u * s g)
      have e := b t (s g)
      rw [cpow, hs] at e
      simp only [cpow, map_mul, eu, hs, one_mul, cmul, mul_one,
        Finset.sum_add_distrib, e, add_zero] at h
      change f (∑ j ∈ Finset.range k, (trace p u).cost (t*g^j)) = 0
      rw [map_sum]
      exact h

end Compression

section Identification

variable (K : Subgroup (B d n)) [K.Normal]

abbrev πK := (QuotientGroup.mk' K).comp (bq d n)

variable (s : (B d n ⧸ K) → Words d) (hs : ∀ a, πK K (s a) = a) (h1 : s 1 = 1)

abbrev AbOfK := Additive (Group.Abelianization K)
def ab (x : K) : AbOfK K := Additive.ofMul (Group.Abelianization.of x)

omit [K.Normal] in
lemma abmul (x y : K) : ab K (x*y) = ab K x + ab K y := by
  unfold ab
  rw [map_mul]
  rfl

omit [K.Normal] in
lemma abone : ab K 1 = 0 := by
  unfold ab
  rw [map_one]
  rfl

omit [K.Normal] in
lemma ontoAb : Function.Surjective (ab K) := by
  intro x
  exact (QuotientGroup.mk'_surjective (commutator K)) (Additive.toMul x)

def sch (hs : ∀ a, πK K (s a) = a) (a : B d n ⧸ K) (w : Words d) : K :=
  ⟨bq d n (s a * w * (s (a * πK K w))⁻¹), by
    have e : πK K (s a * w * (s (a * πK K w))⁻¹) = 1 := by
      rw [map_mul, map_mul, map_inv, hs, hs, mul_inv_cancel]
    exact (QuotientGroup.eq_one_iff _).mp e⟩

def label (hs : ∀ a, πK K (s a) = a) :
    Edges (B d n ⧸ K) d →+ AbOfK K :=
  FreeAbelianGroup.lift fun z => ab K (sch K s hs z.1 (FreeGroup.of z.2))

include hs in
lemma telescope (a : B d n ⧸ K) (w : Words d) :
    C (πK K) (label K s hs) a w = ab K (sch K s hs a w) := by
  let T := fun b v => C (πK K) (label K s hs) b v - ab K (sch K s hs b v)
  apply sub_eq_zero.mp
  apply extend (πK K) T _ _ w a
  · intro b u v
    have e : sch K s hs b (u*v) =
        sch K s hs b u * sch K s hs (b * πK K u) v := by
      apply Subtype.ext
      change bq d n _ = bq d n _ * bq d n _
      rw [← map_mul, map_mul (πK K), ← mul_assoc b (πK K u) (πK K v)]
      simp only [mul_assoc, inv_mul_cancel_left]
    simp only [T, cmul, e, abmul]
    abel
  · intro b i
    simp only [T, cgen, label, FreeAbelianGroup.lift_apply_of, sub_self]

include hs h1 in
lemma vanishes :
    AddSubgroup.closure (rows (πK K) s n) ≤ (label K s hs).ker := by
  apply (test _ _ hs _ _).mpr
  constructor
  · intro a
    rw [telescope]
    have e : sch K s hs 1 (s a) = 1 := by
      apply Subtype.ext
      change bq d n _ = 1
      rw [h1, hs, one_mul, one_mul, mul_inv_cancel, map_one]
    rw [e, abone]
  · intro a w
    rw [telescope]
    have hw : πK K (w^n) = 1 := by
      rw [πK, MonoidHom.comp_apply, map_pow, nth, map_one]
    have e : sch K s hs a (w^n) = 1 := by
      apply Subtype.ext
      change bq d n _ = 1
      rw [hw, mul_one, map_mul, map_mul, map_pow, nth, mul_one, map_inv, mul_inv_cancel]
    rw [e, abone]

include hs h1 in
lemma ontoLabel : Function.Surjective (label K s hs) := by
  intro x
  obtain ⟨k, rfl⟩ := ontoAb K x
  obtain ⟨w, hw⟩ := QuotientGroup.mk'_surjective (powers d n) k.val
  have hp : πK K w = 1 := by
    change QuotientGroup.mk' K (QuotientGroup.mk' _ w) = 1
    rw [hw]
    exact (QuotientGroup.eq_one_iff _).mpr k.property
  have e : sch K s hs 1 w = k := by
    apply Subtype.ext
    change bq d n _ = k.val
    rw [hp, mul_one, h1, one_mul, inv_one, mul_one]
    exact hw
  exact ⟨(trace (πK K) w).cost 1, (telescope K s hs 1 w).trans (congrArg (ab K) e)⟩

-- Conversely, any edge labels annihilating the rows come from the
-- abelianization of K, by descending the walk action to the Burnside group.
include hs in
lemma factor (f : Edges (B d n ⧸ K) d →+ V)
    (hf : AddSubgroup.closure (rows (πK K) s n) ≤ f.ker) :
    ∃ r : AbOfK K →+ V, r.comp (label K s hs) = f := by
  obtain ⟨zero, laws⟩ := (test _ _ hs _ _).mp hf
  let p := πK K
  let ρ : Words d →* Walk (B d n ⧸ K) V :=
    { toFun := fun w => ⟨p w, fun a => C p f a w⟩
      map_one' := by
        change Walk.mk (p 1) (fun a => C p f a 1) = Walk.mk 1 (fun _ => 0)
        simp only [map_one, cone]
      map_mul' := fun u v => by
        change Walk.mk (p (u*v)) (fun a => C p f a (u*v)) =
          Walk.mk (p u * p v) (fun a => C p f a u + C p f (a*p u) v)
        simp only [map_mul, cmul] }
  have hk : powers d n ≤ ρ.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨w,rfl⟩
    have ep : πK K (w^n) = 1 := by
      rw [πK, MonoidHom.comp_apply, map_pow, nth, map_one]
    change Walk.mk (πK K (w^n)) (fun a => C (πK K) f a (w^n)) = Walk.mk 1 (fun _ => 0)
    simp only [laws, ep]
  let R := QuotientGroup.lift (powers d n) ρ hk
  have st (x : K) : (R x.val).step = 1 := by
    obtain ⟨w, hw⟩ := QuotientGroup.mk'_surjective (powers d n) x.val
    rw [← hw]
    change QuotientGroup.mk' K (QuotientGroup.mk' _ w) = 1
    rw [hw]
    exact (QuotientGroup.eq_one_iff _).mpr x.property
  let l : K →* Multiplicative V :=
    { toFun := fun x => Multiplicative.ofAdd ((R x.val).cost 1)
      map_one' := by
        change Multiplicative.ofAdd ((R 1).cost 1) = 1
        rw [map_one]
        rfl
      map_mul' := fun x y => by
        change Multiplicative.ofAdd ((R (x.val*y.val)).cost 1) = _
        rw [map_mul]
        change Multiplicative.ofAdd ((R x.val).cost 1 + (R y.val).cost (1 * (R x.val).step)) = _
        rw [st, mul_one]
        rfl }
  let r : AbOfK K →+ V :=
    { toFun := fun x => ((Group.Abelianization.lift l) x.toMul).toAdd
      map_zero' := by simp
      map_add' := fun x y => by simp }
  refine ⟨r, ?_⟩
  apply FreeAbelianGroup.lift.symm.injective
  funext z
  obtain ⟨a,i⟩ := z
  change r (label K s hs (FreeAbelianGroup.of (a,i))) = f (FreeAbelianGroup.of (a,i))
  rw [label, FreeAbelianGroup.lift_apply_of]
  change ((Group.Abelianization.lift l) (Group.Abelianization.of (sch K s hs a (FreeGroup.of i)))).toAdd = _
  rw [Group.Abelianization.lift_apply_of]
  change C (πK K) f 1 (loop (πK K) s a i) = _
  rw [cloop _ _ _ hs, zero, zero, one_mul, cgen, zero_add, sub_zero]

include hs h1 in
lemma exactIndex :
    (AddSubgroup.closure (rows (πK K) s n)).index = Nat.card (Group.Abelianization K) := by
  let U := AddSubgroup.closure (rows (πK K) s n)
  have e : U = (label K s hs).ker := by
    refine le_antisymm (vanishes K s hs h1) ?_
    have hf : U ≤ (QuotientAddGroup.mk' U).ker := by rw [QuotientAddGroup.ker_mk']
    obtain ⟨r,hr⟩ := factor K s hs _ hf
    intro x hx
    apply (QuotientAddGroup.eq_zero_iff x).mp
    change QuotientAddGroup.mk' U x = 0
    rw [← hr, AddMonoidHom.comp_apply, (AddMonoidHom.mem_ker.mp hx), map_zero]
  change U.index = _
  rw [e, AddSubgroup.index]
  exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _
    (ontoLabel K s hs h1)).toEquiv

end Identification
end
end OMA.S_mo_485088

open OMA.S_mo_485088

theorem OMA.stepOrder (d n m : ℕ)
    (s : H d n m → Words d) (h1 : s 1 = 1) (hs : ∀ a, proj d n m (s a) = a) :
    Nat.card (H d n (m+1)) = Nat.card (H d n m) *
      (AddSubgroup.closure (rows (proj d n m) s n)).index := by
  exact (mulOrder (Subgroup.derivedSeries (B d n) m)).trans
    (congrArg (Nat.card (H d n m) * ·) (exactIndex (Subgroup.derivedSeries (B d n) m) s hs h1).symm)

namespace OMA.S_mo_485088
noncomputable section
variable {D V : Type} [Group D] [AddCommGroup V] {d n : ℕ}
abbrev charge (p : Words d →* D) (f : Edges D d →+ V) := C p f
def ch_mul (p : Words d →* D) (f : Edges D d →+ V) := cmul p f
def ch_gen (p : Words d →* D) (f : Edges D d →+ V) := cgen p f
def ch_pow (p : Words d →* D) (f : Edges D d →+ V) := cpow p f
def ch_test (p : Words d →* D) (s : D → Words d) (hs : ∀ a, p (s a) = a)
    (f : Edges D d →+ V) (k : ℕ) := test p s hs f k
def ch_extend (p : Words d →* D) := @extend D V _ _ d p
theorem expB (x : B d n) : x ^ n = 1 := nth x
end
end OMA.S_mo_485088
