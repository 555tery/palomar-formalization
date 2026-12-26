module

public import BurnsideRankTwo.RecurrenceAssembly

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088

theorem top_exponent_matches_primitiveLength (p k t : ℕ) (hp : p.Prime)
    (hex : 2*t + (p+1)*(p^(k+1))^2 =
      (k+2)*((p^(k+1))^2*(p^2-1)) + 2*(p^(k+1))^2) :
    (t : ℚ) = primitiveLength p ((k+2 : ℕ) : ℚ) ((p : ℚ)^(k+1)) := by
  have hpsq : 1 ≤ p^2 := Nat.one_le_pow _ _ hp.one_lt.le
  have he : (2 : ℚ)*t + ((p : ℚ)+1)*((p : ℚ)^(k+1))^2 =
      ((k+2 : ℕ) : ℚ)*(((p : ℚ)^(k+1))^2*((p : ℚ)^2-1)) +
      2*((p : ℚ)^(k+1))^2 := by
    have hh := congrArg (fun x : ℕ => (x : ℚ)) hex
    push_cast [Nat.cast_sub hpsq] at hh
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hh
  unfold primitiveLength
  nlinarith

/-- Arithmetic from the index factors of log 55, §5. Every index identity
is a hypothesis: no scalar transfer, graph contraction, or top-index
calculation is assumed to have been proved merely by this lemma. -/
theorem scalar_graph_indices_from_factors (p : ℕ) (hp : p.Prime)
    (A C : ℕ → ℕ) (a₁ c₁ : ℕ)
    (hA0 : A 0 = 1) (hC0 : C 0 = 1)
    (hA1 : A 1 = p^a₁) (hC1 : C 1 = p^c₁)
    (ha₁ : 2*a₁ = p*(p-1)) (hc₁ : 2*c₁ = (p-1)*(p-2))
    (hstep : ∀ k : ℕ, ∃ t g : ℕ,
      A (k+2) = p^t * (A k)^(p^2) ∧
      C (k+2) = p^g * C k * (A k)^(p^2-1) ∧
      2*t + (p+1)*(p^(k+1))^2 =
        (k+2)*((p^(k+1))^2*(p^2-1)) + 2*(p^(k+1))^2 ∧
      g + (p+1)*p^(k+1) = t+2) :
    ∃ a c : ℕ → ℕ,
      (∀ k, A k = p^(a k)) ∧ (∀ k, C k = p^(c k)) ∧
      a 0=0 ∧ c 0=0 ∧
      (a 1 : ℚ) = (p : ℚ)*((p : ℚ)-1)/2 ∧
      (c 1 : ℚ) = ((p : ℚ)-1)*((p : ℚ)-2)/2 ∧
      (∀ k : ℕ, (a (k+2) : ℚ) = (p : ℚ)^2*(a k : ℚ) +
        primitiveLength p ((k+2 : ℕ) : ℚ) ((p : ℚ)^(k+1))) ∧
      (∀ k : ℕ, (c (k+2) : ℚ) =
        (c k : ℚ) + ((p : ℚ)^2-1)*(a k : ℚ) +
        primitiveLength p ((k+2 : ℕ) : ℚ) ((p : ℚ)^(k+1)) -
        ((p : ℚ)+1)*(p : ℚ)^(k+1) + 2) := by
  have powers : ∀ k : ℕ, (∃ x, A k = p^x) ∧ (∃ y, C k = p^y) := by
    apply Nat.twoStepInduction
    · exact ⟨⟨0,by simpa using hA0⟩,⟨0,by simpa using hC0⟩⟩
    · exact ⟨⟨a₁,hA1⟩,⟨c₁,hC1⟩⟩
    · intro k hk _
      obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := hk
      obtain ⟨t,g,ht,hg,_,_⟩ := hstep k
      constructor
      · refine ⟨t + x*p^2,?_⟩
        rw [ht,hx,← pow_mul,← pow_add]
      · refine ⟨g + y + x*(p^2-1),?_⟩
        rw [hg,hx,hy,← pow_mul,← pow_add,← pow_add]
  let a : ℕ → ℕ := fun k => Nat.log p (A k)
  let c : ℕ → ℕ := fun k => Nat.log p (C k)
  have ha (k : ℕ) : A k = p^(a k) := by
    obtain ⟨x,hx⟩ := (powers k).1
    dsimp [a]
    rw [hx,Nat.log_pow hp.one_lt]
  have hc (k : ℕ) : C k = p^(c k) := by
    obtain ⟨x,hx⟩ := (powers k).2
    dsimp [c]
    rw [hx,Nat.log_pow hp.one_lt]
  have h0a : a 0=0 := by simp [a,hA0]
  have h0c : c 0=0 := by simp [c,hC0]
  have h1a : a 1=a₁ := by simp [a,hA1,Nat.log_pow hp.one_lt]
  have h1c : c 1=c₁ := by simp [c,hC1,Nat.log_pow hp.one_lt]
  have hpa : 1 ≤ p := hp.one_lt.le
  have hp2 : 2 ≤ p := hp.two_le
  have hpsq : 1 ≤ p^2 := Nat.one_le_pow _ _ hpa
  have ha1q : (a 1 : ℚ) = (p : ℚ)*((p : ℚ)-1)/2 := by
    rw [h1a]
    have he : (2 : ℚ)*(a₁ : ℚ) = (p : ℚ)*((p : ℚ)-1) := by
      have hh := congrArg (fun x : ℕ => (x : ℚ)) ha₁
      push_cast [Nat.cast_sub hpa] at hh
      exact hh
    nlinarith
  have hc1q : (c 1 : ℚ) = ((p : ℚ)-1)*((p : ℚ)-2)/2 := by
    rw [h1c]
    have he : (2 : ℚ)*(c₁ : ℚ) = ((p : ℚ)-1)*((p : ℚ)-2) := by
      have hh := congrArg (fun x : ℕ => (x : ℚ)) hc₁
      push_cast [Nat.cast_sub hpa, Nat.cast_sub hp2] at hh
      exact hh
    nlinarith
  refine ⟨a,c,ha,hc,h0a,h0c,ha1q,hc1q,?_,?_⟩
  · intro k
    obtain ⟨t,g,ht,hg,hex,hgexp⟩ := hstep k
    have hnat : a (k+2) = t + a k*p^2 := by
      change Nat.log p (A (k+2)) = _
      rw [ht]
      conv_lhs => rw [ha k]
      rw [← pow_mul, ← pow_add, Nat.log_pow hp.one_lt]
    have htop := top_exponent_matches_primitiveLength p k t hp hex
    have hnatq := congrArg (fun x : ℕ => (x : ℚ)) hnat
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at hnatq
    nlinarith [hnatq, htop]
  · intro k
    obtain ⟨t,g,ht,hg,hex,hgexp⟩ := hstep k
    have hnat : c (k+2) = g + c k + a k*(p^2-1) := by
      change Nat.log p (C (k+2)) = _
      rw [hg]
      conv_lhs => rw [hc k, ha k]
      rw [← pow_mul, ← pow_add, ← pow_add, Nat.log_pow hp.one_lt]
    have htop := top_exponent_matches_primitiveLength p k t hp hex
    have hgq : (g : ℚ)+((p : ℚ)+1)*(p : ℚ)^(k+1) = (t : ℚ)+2 := by
      exact_mod_cast hgexp
    have hnatq := congrArg (fun x : ℕ => (x : ℚ)) hnat
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hpsq, Nat.cast_one] at hnatq
    nlinarith [hnatq, htop, hgq]

theorem order_from_index_factors (p : ℕ) (hp : p.Prime)
    (A C : ℕ → ℕ) (a₁ c₁ : ℕ)
    (hindex : ∀ k : ℕ, ∀ [NeZero (p^k)],
      (analyticRelationLattice (p^k)).relIndex (analyticCycleLattice (p^k)) = C k)
    (hA0 : A 0 = 1) (hC0 : C 0 = 1)
    (hA1 : A 1 = p^a₁) (hC1 : C 1 = p^c₁)
    (ha₁ : 2*a₁ = p*(p-1)) (hc₁ : 2*c₁ = (p-1)*(p-2))
    (hstep : ∀ k : ℕ, ∃ t g : ℕ,
      A (k+2) = p^t * (A k)^(p^2) ∧
      C (k+2) = p^g * C k * (A k)^(p^2-1) ∧
      2*t + (p+1)*(p^(k+1))^2 =
        (k+2)*((p^(k+1))^2*(p^2-1)) + 2*(p^(k+1))^2 ∧
      g + (p+1)*p^(k+1) = t+2)
    (k : ℕ) :
    Finite (H 2 (p^k) 2) ∧ Nat.card (H 2 (p^k) 2) = p^closedExponent p k ∧
      2*(p-1)*closedExponent p k + (p^k-1)*(p^k+2*p) =
        (p-1)*(k*(p^k)^2+6*k) := by
  obtain ⟨a,c,ha,hc,a0,c0,a1,c1,astep,cstep⟩ :=
    scalar_graph_indices_from_factors p hp A C a₁ c₁ hA0 hC0 hA1 hC1 ha₁ hc₁ hstep
  apply order_from_index_recurrences p hp a c ?_ a0 c0 a1 c1 astep cstep k
  intro j _
  rw [hindex j,hc j]

#print axioms scalar_graph_indices_from_factors
#print axioms order_from_index_factors

end BurnsideRankTwo
