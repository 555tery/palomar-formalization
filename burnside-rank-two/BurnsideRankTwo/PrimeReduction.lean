module

public import BurnsideRankTwo.PrimeLineLattice
public import BurnsideRankTwo.PrimeIncidenceLinear

@[expose] public section

namespace BurnsideRankTwo

open scoped BigOperators

variable (p : ℕ) [Fact p.Prime]

def primeReduction : ((ZMod p × ZMod p) → ℤ) →+ ((ZMod p × ZMod p) → ZMod p) where
  toFun f v := (f v : ZMod p)
  map_zero' := by ext v; simp
  map_add' f g := by ext v; simp

theorem primeReduction_surjective : Function.Surjective (primeReduction p) := by
  intro f
  refine ⟨fun v => (f v).val,?_⟩
  funext v
  change (((f v).val : ℤ) : ZMod p) = f v
  rw [Int.cast_natCast,ZMod.natCast_zmod_val]

theorem primeReduction_kernel_le : (primeReduction p).ker ≤ primeLineLattice p := by
  intro f hf
  have he (v : ZMod p × ZMod p) : (f v : ZMod p) = 0 := congrFun hf v
  have hex (v : ZMod p × ZMod p) : ∃ t : ℤ, f v = (p : ℤ) * t :=
    (CharP.intCast_eq_zero_iff (ZMod p) p _).mp (he v)
  choose g hg using hex
  have heq : f = (p : ℤ) • g := by
    funext v
    simpa [Pi.smul_apply, zsmul_eq_mul] using hg v
  rw [heq]
  exact primeMultiple_mem p g

noncomputable def primeReducedLattice : Submodule (ZMod p) ((ZMod p × ZMod p) → ZMod p) where
  carrier := ((primeLineLattice p).map (primeReduction p) : Set _)
  zero_mem' := AddSubgroup.zero_mem _
  add_mem' := AddSubgroup.add_mem _
  smul_mem' r f hf := by
    obtain ⟨g,hg,rfl⟩ := hf
    refine ⟨r.val • g, (primeLineLattice p).nsmul_mem hg _,?_⟩
    rw [map_nsmul]
    funext v
    simp only [Pi.smul_apply,nsmul_eq_mul,smul_eq_mul]
    rw [ZMod.natCast_zmod_val]

noncomputable def primeLineSpan : Submodule (ZMod p) ((ZMod p × ZMod p) → ZMod p) :=
  Submodule.span _ (Set.range (primeReduction p ∘ primeSlopeRow p) ∪
    Set.range (primeReduction p ∘ primeVerticalRow p))

theorem primeLineSpan_eq_reducedLattice : primeLineSpan p = primeReducedLattice p := by
  apply le_antisymm
  · rw [primeLineSpan, Submodule.span_le]
    rintro _ (⟨cb,rfl⟩ | ⟨b,rfl⟩)
    · exact ⟨primeSlopeRow p cb,primeSlopeRow_mem p cb,rfl⟩
    · exact ⟨primeVerticalRow p b,primeVerticalRow_mem p b,rfl⟩
  · intro f hf
    obtain ⟨g,hg,rfl⟩ := hf
    have hsub : primeLineLattice p ≤ (primeLineSpan p).toAddSubgroup.comap (primeReduction p) := by
      rw [primeLineLattice, AddSubgroup.closure_le]
      rintro _ (⟨cb,rfl⟩ | ⟨b,rfl⟩)
      · exact Submodule.subset_span (Or.inl ⟨cb,rfl⟩)
      · exact Submodule.subset_span (Or.inr ⟨b,rfl⟩)
    exact hsub hg

def rawMonomial (i j : ℕ) (v : ZMod p × ZMod p) : ZMod p :=
  v.1^i * v.2^j

def degreeSpan (d : ℕ) : Submodule (ZMod p) ((ZMod p × ZMod p) → ZMod p) :=
  Submodule.span _ {f | ∃ i j : ℕ, i+j ≤ d ∧ f = rawMonomial p i j}

theorem rawMonomial_mem {i j d : ℕ} (h : i+j ≤ d) : rawMonomial p i j ∈ degreeSpan p d :=
  Submodule.subset_span ⟨i,j,h,rfl⟩

theorem degreeSpan_one_mem (d : ℕ) : (1 : (ZMod p × ZMod p) → ZMod p) ∈ degreeSpan p d := by
  convert rawMonomial_mem p (i:=0) (j:=0) (d:=d) (by omega) using 1
  funext v
  simp [rawMonomial]

theorem degreeSpan_mul_mem {d e : ℕ} {f g : (ZMod p × ZMod p) → ZMod p}
    (hf : f ∈ degreeSpan p d) (hg : g ∈ degreeSpan p e) :
    f*g ∈ degreeSpan p (d+e) := by
  apply Submodule.span_induction₂ (p:=fun x y _ _ => x*y ∈ degreeSpan p (d+e)) _ _ _ _ _ _ _ hf hg
  · rintro _ _ ⟨i,j,hij,rfl⟩ ⟨k,l,hkl,rfl⟩
    have he : rawMonomial p i j * rawMonomial p k l = rawMonomial p (i+k) (j+l) := by
      funext v
      simp only [Pi.mul_apply,rawMonomial,pow_add]
      ring
    rw [he]
    exact rawMonomial_mem p (by omega)
  · intro y _
    simp
  · intro x _
    simp
  · intro x y z _ _ _ hx hy
    rw [add_mul]
    exact (degreeSpan p _).add_mem hx hy
  · intro x y z _ _ _ hx hy
    rw [mul_add]
    exact (degreeSpan p _).add_mem hx hy
  · intro r x y _ _ h
    have he : (r • x)*y = r • (x*y) := by funext v; simp [Pi.smul_apply,smul_eq_mul,mul_assoc]
    rw [he]
    exact (degreeSpan p _).smul_mem _ h
  · intro r x y _ _ h
    have he : x*(r • y) = r • (x*y) := by funext v; simp [Pi.smul_apply,smul_eq_mul,mul_left_comm]
    rw [he]
    exact (degreeSpan p _).smul_mem _ h

theorem degreeSpan_pow_mem {f : (ZMod p × ZMod p) → ZMod p}
    (hf : f ∈ degreeSpan p 1) (d : ℕ) :
    f^d ∈ degreeSpan p d := by
  induction d with
  | zero => rw [pow_zero]; exact degreeSpan_one_mem p 0
  | succ d ih =>
    rw [pow_succ]
    exact degreeSpan_mul_mem p ih hf

theorem coordinateOne_mem : (Prod.fst : ZMod p × ZMod p → ZMod p) ∈ degreeSpan p 1 := by
  convert rawMonomial_mem p (i:=1) (j:=0) (d:=1) (by decide) using 1
  funext v
  simp [rawMonomial]

theorem coordinateTwo_mem : (Prod.snd : ZMod p × ZMod p → ZMod p) ∈ degreeSpan p 1 := by
  convert rawMonomial_mem p (i:=0) (j:=1) (d:=1) (by decide) using 1
  funext v
  simp [rawMonomial]

theorem affineFunction_mem (c d b : ZMod p) :
    (fun v : ZMod p × ZMod p => c*v.1+d*v.2-b) ∈ degreeSpan p 1 := by
  have hf : (c • (Prod.fst : ZMod p × ZMod p → ZMod p)) ∈ degreeSpan p 1 :=
    (degreeSpan p 1).smul_mem c (coordinateOne_mem p)
  have hg : (d • (Prod.snd : ZMod p × ZMod p → ZMod p)) ∈ degreeSpan p 1 :=
    (degreeSpan p 1).smul_mem d (coordinateTwo_mem p)
  have hb : (b • (1 : (ZMod p × ZMod p) → ZMod p)) ∈ degreeSpan p 1 :=
    (degreeSpan p 1).smul_mem b (degreeSpan_one_mem p 1)
  convert (degreeSpan p 1).sub_mem ((degreeSpan p 1).add_mem hf hg) hb using 1
  funext v
  simp [Pi.smul_apply,smul_eq_mul]

theorem primeDeltaField (a : ZMod p) : (if a = 0 then 1 else 0) = 1 - a^(p-1) := by
  by_cases ha : a = 0
  · have hn : p-1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
    simp [ha, zero_pow hn]
  · simp [ha,ZMod.pow_card_sub_one_eq_one ha]

theorem reducedSlope_in_degreeSpan (cb : ZMod p × ZMod p) :
    primeReduction p (primeSlopeRow p cb) ∈ degreeSpan p (p-1) := by
  have he : primeReduction p (primeSlopeRow p cb) =
      1 - (fun v : ZMod p × ZMod p => -cb.1*v.1+1*v.2-cb.2) ^ (p-1) := by
    funext v
    simp only [primeReduction,primeSlopeRow,fiberIndicator,primeSlopeForm,
      AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.sub_apply,Pi.one_apply,Pi.pow_apply]
    have hiff : v.2-cb.1*v.1 = cb.2 ↔ -cb.1*v.1+1*v.2-cb.2=0 := by
      constructor <;> intro h <;> linear_combination h
    by_cases h : v.2-cb.1*v.1 = cb.2
    · have hz := hiff.mp h
      have hd := primeDeltaField p (-cb.1*v.1+1*v.2-cb.2)
      rw [if_pos hz] at hd
      simpa [h] using hd
    · have hz : -cb.1*v.1+1*v.2-cb.2 ≠ 0 := fun h0 => h (hiff.mpr h0)
      have hd := primeDeltaField p (-cb.1*v.1+1*v.2-cb.2)
      rw [if_neg hz] at hd
      simpa [h] using hd
  rw [he]
  exact (degreeSpan p _).sub_mem (degreeSpan_one_mem p _)
    (degreeSpan_pow_mem p (affineFunction_mem p _ _ _) _)

theorem reducedVertical_in_degreeSpan (b : ZMod p) :
    primeReduction p (primeVerticalRow p b) ∈ degreeSpan p (p-1) := by
  have he : primeReduction p (primeVerticalRow p b) =
      1 - (fun v : ZMod p × ZMod p => 1*v.1+0*v.2-b) ^ (p-1) := by
    funext v
    simp only [primeReduction,primeVerticalRow,fiberIndicator,primeVerticalForm,
      AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.sub_apply,Pi.one_apply,Pi.pow_apply]
    simp only [one_mul,zero_mul,add_zero]
    by_cases h : v.1 = b
    · have hz : v.1-b=0 := sub_eq_zero.mpr h
      simpa [h,hz] using primeDeltaField p (v.1-b)
    · have hz : v.1-b ≠ 0 := fun h0 => h (sub_eq_zero.mp h0)
      simpa [h,hz] using primeDeltaField p (v.1-b)
  rw [he]
  exact (degreeSpan p _).sub_mem (degreeSpan_one_mem p _)
    (degreeSpan_pow_mem p (affineFunction_mem p _ _ _) _)

theorem primeLineSpan_le_degreeSpan : primeLineSpan p ≤ degreeSpan p (p-1) := by
  rw [primeLineSpan, Submodule.span_le]
  rintro _ (⟨cb,rfl⟩ | ⟨b,rfl⟩)
  · exact reducedSlope_in_degreeSpan p cb
  · exact reducedVertical_in_degreeSpan p b

#print axioms primeReduction_kernel_le
#print axioms primeLineSpan_le_degreeSpan

end BurnsideRankTwo
