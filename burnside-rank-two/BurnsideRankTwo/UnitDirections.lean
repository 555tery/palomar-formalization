module

public import BurnsideRankTwo.DirectionCharts

@[expose] public section

namespace BurnsideRankTwo

variable {R : Type*} [CommRing R]

theorem unique_direction_of_unit (x y : R) (hu : IsUnit x ∨ IsUnit y) :
    ∃! i : R ⊕ {c : R // ¬ IsUnit c}, (x,y) ∈ directionLine i := by
  by_cases hx : IsUnit x
  · obtain ⟨u,rfl⟩ := hx
    let c : R := y * (↑(u⁻¹) : R)
    have hc : y = c * (u : R) := by
      simp [c, mul_assoc]
    refine ⟨Sum.inl c, (mem_slope _ _).2 hc, ?_⟩
    intro i hi
    rcases i with a | a
    · have ha := (mem_slope a _).1 hi
      have he : a = c := by
        calc
          a = (a*(u : R)) * (↑(u⁻¹) : R) := by simp [mul_assoc]
          _ = c := by rw [← ha]; rfl
      exact congrArg Sum.inl he
    · have ha := (mem_vertical a.val _).1 hi
      exact False.elim (a.property (isUnit_iff_exists_inv.2
        ⟨y * (↑(u⁻¹) : R), by rw [← mul_assoc, ← ha]; simp⟩))
  · obtain ⟨u,rfl⟩ := hu.resolve_left hx
    let c : R := x * (↑(u⁻¹) : R)
    have hc : x = c * (u : R) := by simp [c, mul_assoc]
    have hn : ¬ IsUnit c := fun h => hx (hc.symm ▸ h.mul u.isUnit)
    refine ⟨Sum.inr ⟨c,hn⟩, (mem_vertical _ _).2 hc, ?_⟩
    intro i hi
    rcases i with a | a
    · have ha := (mem_slope a _).1 hi
      exact False.elim (hx (isUnit_iff_exists_inv.2
        ⟨a * (↑(u⁻¹) : R), by rw [← mul_assoc, mul_comm x a, ← ha]; simp⟩))
    · have ha := (mem_vertical a.val _).1 hi
      have he : a.val = c := by
        calc
          a.val = (a.val*(u : R)) * (↑(u⁻¹) : R) := by simp [mul_assoc]
          _ = c := by rw [← ha]; rfl
      exact congrArg Sum.inr (Subtype.ext he)

end BurnsideRankTwo
