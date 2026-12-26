module

public import BurnsideRankTwo.SignedScalarSaturation

@[expose] public section

namespace BurnsideRankTwo

local instance (p k : ℕ) [Fact p.Prime] : NeZero (p^k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem prime_signedScalarQ_index (p : ℕ) [Fact p.Prime] :
    ((directionSum (directionLine (R := ZMod (p^(0+1))))).map (signedScalarQProjection p 0)).relIndex
      (signedScalarQProjection p 0).range = p^(p*(p-1)/2) := by
  rw [signedScalarQ_directionSum_relIndex]
  obtain ⟨t,ht,hex⟩ := scalarTop_index p 0
  rw [ht]
  have hp : p.Prime := Fact.out
  have hp2 : 1 ≤ p^2 := by nlinarith [hp.two_le]
  have hsub : p^2-1+1=p^2 := Nat.sub_add_cancel hp2
  have hmul : p*(p-1)=p^2-p := by
    rw [Nat.mul_sub_left_distrib,mul_one,pow_two]
  simp only [pow_zero,one_pow,mul_one,one_mul,Nat.zero_add] at hex
  have ht' : t=p*(p-1)/2 := by omega
  rw [ht']

#print axioms prime_signedScalarQ_index

end BurnsideRankTwo
