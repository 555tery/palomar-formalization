module

public import BurnsideRankTwo.PrimitiveKernel
public import BurnsideRankTwo.DirectionCount

@[expose] public section

namespace BurnsideRankTwo

variable {R : Type*} [CommRing R]

def slopeLine (c : R) : AddSubgroup (R × R) := linearKernel (-c) 1
def verticalLine (c : R) : AddSubgroup (R × R) := linearKernel 1 (-c)

theorem mem_slope (c : R) (v : R × R) :
    v ∈ slopeLine c ↔ v.2 = c * v.1 := by
  change -c * v.1 + 1 * v.2 = 0 ↔ _
  constructor <;> intro h <;> linear_combination h

theorem mem_vertical (c : R) (v : R × R) :
    v ∈ verticalLine c ↔ v.1 = c * v.2 := by
  change 1 * v.1 + -c * v.2 = 0 ↔ _
  constructor <;> intro h <;> linear_combination h

def directionLine (x : R ⊕ {c : R // ¬ IsUnit c}) : AddSubgroup (R × R) :=
  match x with
  | Sum.inl c => slopeLine c
  | Sum.inr c => verticalLine c.val

theorem directionLine_injective : Function.Injective (directionLine (R := R)) := by
  intro x y h
  rcases x with a | a <;> rcases y with b | b
  · change slopeLine a = slopeLine b at h
    have ha : ((1,a) : R × R) ∈ slopeLine a := (mem_slope a _).2 (by simp)
    have hb : ((1,a) : R × R) ∈ slopeLine b := h ▸ ha
    have eq : a = b := by simpa using (mem_slope b _).1 hb
    subst b
    rfl
  · change slopeLine a = verticalLine b.val at h
    have ha : ((1,a) : R × R) ∈ slopeLine a := (mem_slope a _).2 (by simp)
    have hb : ((1,a) : R × R) ∈ verticalLine b.val := h ▸ ha
    exact False.elim (b.property (isUnit_iff_exists_inv.2
      ⟨a, ((mem_vertical b.val _).1 hb).symm⟩))
  · change verticalLine a.val = slopeLine b at h
    have hb : ((1,b) : R × R) ∈ slopeLine b := (mem_slope b _).2 (by simp)
    have ha : ((1,b) : R × R) ∈ verticalLine a.val := h.symm ▸ hb
    exact False.elim (a.property (isUnit_iff_exists_inv.2
      ⟨b, ((mem_vertical a.val _).1 ha).symm⟩))
  · change verticalLine a.val = verticalLine b.val at h
    have ha : ((a.val,1) : R × R) ∈ verticalLine a.val := (mem_vertical a.val _).2 (by simp)
    have hb : ((a.val,1) : R × R) ∈ verticalLine b.val := h ▸ ha
    have eq : a.val = b.val := by simpa using (mem_vertical b.val _).1 hb
    exact congrArg Sum.inr (Subtype.ext eq)

def primitiveKernelSet (R : Type*) [CommRing R] : Set (AddSubgroup (R × R)) :=
  {S | ∃ a b : R, (IsUnit a ∨ IsUnit b) ∧ S = linearKernel a b}

theorem directionLine_range :
    Set.range (directionLine (R := R)) = primitiveKernelSet R := by
  ext S
  constructor
  · rintro ⟨x, rfl⟩
    rcases x with c | c
    · exact ⟨-c, 1, Or.inr isUnit_one, rfl⟩
    · exact ⟨1, -c.val, Or.inl isUnit_one, rfl⟩
  · rintro ⟨a, b, hab, rfl⟩
    by_cases hb : IsUnit b
    · obtain ⟨u, rfl⟩ := hb
      refine ⟨Sum.inl (-(↑(u⁻¹) : R) * a), ?_⟩
      change slopeLine _ = linearKernel a (u : R)
      ext v
      rw [mem_slope]
      exact (kernel_graph_right a v.1 v.2 u).symm
    · obtain ⟨u, rfl⟩ := hab.resolve_right hb
      let c := -(↑(u⁻¹) : R) * b
      have hc : ¬ IsUnit c := by
        intro hu
        apply hb
        have h : -(u : R) * c = b := by
          dsimp [c]
          calc
            -(u : R) * (-(↑(u⁻¹) : R) * b) =
                ((u : R) * (↑(u⁻¹) : R)) * b := by ring
            _ = b := by simp
        exact h ▸ (u.isUnit.neg.mul hu)
      refine ⟨Sum.inr ⟨c,hc⟩, ?_⟩
      change verticalLine c = linearKernel (u : R) b
      ext v
      rw [mem_vertical]
      change v.1 = c * v.2 ↔ (u : R) * v.1 + b * v.2 = 0
      rw [add_comm]
      simpa [c, mul_assoc] using (kernel_graph_right b v.2 v.1 u).symm

theorem primitive_direction_count (p k : ℕ) (hp : p.Prime) :
    Nat.card (primitiveKernelSet (ZMod (p ^ (k + 1)))) = (p + 1) * p ^ k := by
  rw [← directionLine_range]
  exact (Nat.card_congr (Equiv.ofInjective _ directionLine_injective)).symm.trans
    (normalized_direction_count p k hp)

end BurnsideRankTwo
