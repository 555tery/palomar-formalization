module

public import BurnsideRankTwo.PowerLiftBlocks

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088
open scoped BigOperators

/-- In exponent m, the m-power path of a repeated word is the
corresponding multiple of its m-power path. -/
theorem repeated_word_power_chain {D : Type} [Group D] {d : ℕ}
    (P : Words d →* D) (m r : ℕ) (u : Words d) (b : D)
    (hexp : ∀ g : D, g^m=1) :
    (trace P ((u^r)^m)).cost b = r • (trace P (u^m)).cost b := by
  rw [← pow_mul, Nat.mul_comm r m, pow_mul]
  change C P (AddMonoidHom.id (Edges D d)) b ((u^m)^r) = _
  rw [cpow]
  have h : P (u^m)=1 := by rw [map_pow,hexp]
  simp [h, C]

/-- Different words of equal displacement differ by a norm of a cycle.
Thus nonprimitive power chains reduce to multiples of primitive ones
modulo the norm-cycle lattice, as in log55 §3. -/
theorem nonprimitive_power_chain_reduction {D : Type} [Group D] {d : ℕ}
    (P : Words d →* D) (m r : ℕ) (w u : Words d) (b : D)
    (hexp : ∀ g : D, g^m=1) (h : P w = P (u^r)) :
    (trace P (w^m)).cost b =
      r • (trace P (u^m)).cost b +
        translatedNorm b (P w) m ((trace P w).cost 1-(trace P (u^r)).cost 1) ∧
    ((trace P w).cost 1-(trace P (u^r)).cost 1) ∈ (edgeBoundary P).ker := by
  constructor
  · have hh := power_trace_difference P w (u^r) h m b
    rw [repeated_word_power_chain P m r u b hexp] at hh
    have hx := congrArg (fun z : Edges D d => z + r • (trace P (u^m)).cost b) hh
    simpa [sub_add_cancel, add_comm] using hx
  · exact trace_difference_cycle P w (u^r) h

#print axioms repeated_word_power_chain
#print axioms nonprimitive_power_chain_reduction

end BurnsideRankTwo
