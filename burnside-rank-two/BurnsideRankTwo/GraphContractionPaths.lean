module

public import BurnsideRankTwo.CycleGenerators

@[expose] public section

namespace BurnsideRankTwo
open OMA.S_mo_485088

/-- A state-dependent walk whose path label is a word, not just its abelian
edge chain. This distinguishes repeated paths from repeated displacements. -/
structure PathWalk (D W : Type*) where
  step : D
  word : D → W

instance {D W : Type*} [Group D] [Group W] : Group (PathWalk D W) where
  one := ⟨1, fun _ => 1⟩
  mul x y := ⟨x.step * y.step, fun a => x.word a * y.word (a * x.step)⟩
  inv x := ⟨x.step⁻¹, fun a => (x.word (a*x.step⁻¹))⁻¹⟩
  mul_assoc x y z := by
    change PathWalk.mk ((x.step*y.step)*z.step)
      (fun a => (x.word a*y.word (a*x.step))*z.word (a*(x.step*y.step))) =
      PathWalk.mk (x.step*(y.step*z.step))
      (fun a => x.word a*(y.word (a*x.step)*z.word ((a*x.step)*y.step)))
    simp only [mul_assoc]
  one_mul x := by
    change PathWalk.mk (1*x.step) (fun a => 1*x.word (a*1)) = x
    simp
  mul_one x := by
    change PathWalk.mk (x.step*1) (fun a => x.word a*1) = x
    simp
  inv_mul_cancel x := by
    change PathWalk.mk (x.step⁻¹*x.step)
      (fun a => (x.word (a*x.step⁻¹))⁻¹*x.word (a*x.step⁻¹)) =
      PathWalk.mk 1 (fun _ => 1)
    simp

variable {D E : Type} [Group D] [Group E] {d e : ℕ}

def contractTrace (p : Words d →* D) (label : D → Fin d → Words e) :
    Words d →* PathWalk D (Words e) :=
  FreeGroup.lift fun i => ⟨p (FreeGroup.of i), fun a => label a i⟩

def contractWord (p : Words d →* D) (label : D → Fin d → Words e)
    (a : D) (w : Words d) : Words e :=
  (contractTrace p label w).word a

theorem contractStep (p : Words d →* D) (label : D → Fin d → Words e)
    (w : Words d) : (contractTrace p label w).step = p w := by
  let st : PathWalk D (Words e) →* D :=
    ⟨⟨PathWalk.step, rfl⟩, fun _ _ => rfl⟩
  have he : st.comp (contractTrace p label) = p := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply, contractTrace, FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun he w

@[simp] theorem contractWord_one (p : Words d →* D) (label : D → Fin d → Words e)
    (a : D) : contractWord p label a 1 = 1 := by
  unfold contractWord
  rw [map_one]
  rfl

@[simp] theorem contractWord_gen (p : Words d →* D) (label : D → Fin d → Words e)
    (a : D) (i : Fin d) : contractWord p label a (FreeGroup.of i) = label a i := by
  unfold contractWord contractTrace
  rw [FreeGroup.lift_apply_of]

theorem contractWord_mul (p : Words d →* D) (label : D → Fin d → Words e)
    (a : D) (u v : Words d) :
    contractWord p label a (u*v) =
      contractWord p label a u * contractWord p label (a*p u) v := by
  unfold contractWord
  rw [map_mul]
  change _ * (contractTrace p label v).word (a*(contractTrace p label u).step) = _
  rw [contractStep]

theorem contractWord_inv (p : Words d →* D) (label : D → Fin d → Words e)
    (a : D) (w : Words d) :
    contractWord p label a w⁻¹ = (contractWord p label (a*(p w)⁻¹) w)⁻¹ := by
  unfold contractWord
  rw [map_inv]
  change ((contractTrace p label w).word (a*(contractTrace p label w).step⁻¹))⁻¹ = _
  rw [contractStep]

/-- Every state-dependent edge replacement that has the correct endpoint
has the correct endpoint on all paths. -/
theorem contractWord_endpoint (p : Words d →* D) (q : Words e →* E)
    (vertex : D → E) (label : D → Fin d → Words e)
    (hlabel : ∀ a i, vertex (a*p (FreeGroup.of i)) = vertex a*q (label a i))
    (a : D) (w : Words d) :
    vertex (a*p w) = vertex a*q (contractWord p label a w) := by
  induction w using FreeGroup.induction_on generalizing a with
  | one => simp
  | of i => simpa using hlabel a i
  | inv_of i ih =>
    rw [map_inv, contractWord_inv, map_inv, contractWord_gen]
    have h := hlabel (a*(p (FreeGroup.of i))⁻¹) i
    rw [inv_mul_cancel_right] at h
    rw [h, mul_inv_cancel_right]
  | mul u v hu hv =>
    rw [map_mul, ← mul_assoc, hv, hu, contractWord_mul, map_mul, mul_assoc]

def contractEdges (q : Words e →* E) (vertex : D → E)
    (label : D → Fin d → Words e) : Edges D d →+ Edges E e :=
  FreeAbelianGroup.lift fun z => (trace q (label z.1 z.2)).cost (vertex z.1)

theorem contract_trace (p : Words d →* D) (q : Words e →* E)
    (vertex : D → E) (label : D → Fin d → Words e)
    (hlabel : ∀ a i, vertex (a*p (FreeGroup.of i)) = vertex a*q (label a i))
    (a : D) (w : Words d) :
    contractEdges q vertex label ((trace p w).cost a) =
      (trace q (contractWord p label a w)).cost (vertex a) := by
  let f := contractEdges q vertex label
  let T := fun b v => C p f b v -
    C q (AddMonoidHom.id (Edges E e)) (vertex b) (contractWord p label b v)
  apply sub_eq_zero.mp
  apply extend p T _ _ w a
  · intro b u v
    simp only [T, cmul, contractWord_mul, ← contractWord_endpoint p q vertex label hlabel]
    abel
  · intro b i
    simp only [T, cgen, contractWord_gen]
    change f (FreeAbelianGroup.of (b,i)) - (trace q (label b i)).cost (vertex b) = 0
    rw [show f (FreeAbelianGroup.of (b,i)) = (trace q (label b i)).cost (vertex b) by
      simp [f, contractEdges, FreeAbelianGroup.lift_apply_of], sub_self]

def contractVertices (vertex : D → E) : FreeAbelianGroup D →+ FreeAbelianGroup E :=
  FreeAbelianGroup.lift fun a => FreeAbelianGroup.of (vertex a)

theorem contract_boundary (p : Words d →* D) (q : Words e →* E)
    (vertex : D → E) (label : D → Fin d → Words e)
    (hlabel : ∀ a i, vertex (a*p (FreeGroup.of i)) = vertex a*q (label a i))
    (z : Edges D d) :
    edgeBoundary q (contractEdges q vertex label z) =
      contractVertices vertex (edgeBoundary p z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of z =>
    obtain ⟨a,i⟩ := z
    rw [contractEdges, FreeAbelianGroup.lift_apply_of]
    change C q (edgeBoundary q) (vertex a) (label a i) = _
    rw [trace_boundary, ← hlabel a i, edgeBoundary, FreeAbelianGroup.lift_apply_of, map_sub]
    simp [contractVertices, FreeAbelianGroup.lift_apply_of]
  | neg z hz => simp only [map_neg, hz]
  | add z t hz ht => simp only [map_add, hz, ht]

theorem contract_cycles (p : Words d →* D) (q : Words e →* E)
    (vertex : D → E) (label : D → Fin d → Words e)
    (hlabel : ∀ a i, vertex (a*p (FreeGroup.of i)) = vertex a*q (label a i)) :
    (edgeBoundary p).ker.map (contractEdges q vertex label) ≤ (edgeBoundary q).ker := by
  rintro _ ⟨z,hz,rfl⟩
  change edgeBoundary q (contractEdges q vertex label z) = 0
  rw [contract_boundary p q vertex label hlabel,
    show edgeBoundary p z = 0 from hz, map_zero]

theorem contractWord_shift (p : Words d →* D) (label : D → Fin d → Words e)
    (t : D) (ht : ∀ a i, label (t*a) i = label a i) (a : D) (w : Words d) :
    contractWord p label (t*a) w = contractWord p label a w := by
  induction w using FreeGroup.induction_on generalizing a with
  | one => simp
  | of i => simpa using ht a i
  | inv_of i ih =>
    rw [contractWord_inv, contractWord_inv, mul_assoc, ih]
  | mul u v hu hv =>
    rw [contractWord_mul, contractWord_mul, hu, mul_assoc, hv]

/-- A block whose displacement preserves residue labels contracts repeated
copies of that block to ordinary powers of a single coarse word. -/
theorem contractWord_pow_of_period {D' : Type} [CommGroup D'] (p : Words d →* D')
    (label : D' → Fin d → Words e) (a : D') (w : Words d)
    (hperiod : ∀ b i, label (p w*b) i = label b i) (k : ℕ) :
    contractWord p label a (w^k) = (contractWord p label a w)^k := by
  have hpow (j : ℕ) (b : D') (i : Fin d) :
      label (p w^j*b) i = label b i := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_assoc, hperiod, ih]
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ, contractWord_mul, ih, map_pow]
    rw [mul_comm a (p w^k), contractWord_shift p label (p w^k) (hpow k) a w]

theorem contract_power_block {D' : Type} [CommGroup D'] (p : Words d →* D') (q : Words e →* E)
    (vertex : D' → E) (label : D' → Fin d → Words e)
    (hlabel : ∀ a i, vertex (a*p (FreeGroup.of i)) = vertex a*q (label a i))
    (a : D') (w : Words d) (r k : ℕ)
    (hperiod : ∀ b i, label (p (w^r)*b) i = label b i) :
    contractEdges q vertex label ((trace p (w^(r*k))).cost a) =
      (trace q ((contractWord p label a (w^r))^k)).cost (vertex a) := by
  rw [contract_trace p q vertex label hlabel, pow_mul,
    contractWord_pow_of_period p label a (w^r) hperiod k]

end BurnsideRankTwo
