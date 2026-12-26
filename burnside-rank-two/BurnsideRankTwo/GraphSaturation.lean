module

public import BurnsideRankTwo.GraphSaturationUpper
public import BurnsideRankTwo.ChartCharacters
public import BurnsideRankTwo.AnalyticPresentation

@[expose] public section

namespace BurnsideRankTwo

open OMA.S_mo_485088
open scoped BigOperators

variable {R : Type} [CommRing R] [IsDomain R] {n : ℕ} [NeZero n] {ζ : R}

noncomputable def chartPath (hζ : IsPrimitiveRoot ζ n) (i : Chart n) : R×R :=
  C (Binary.P n) (charEdgeEval (chartChar hζ.pow_eq_one i)) 1 (chartWord i)

noncomputable def chartProjection (hζ : IsPrimitiveRoot ζ n) :
    Edges (Binary.A n) 2 →+ (Chart n → R×R) where
  toFun e i := charEdgeEval (chartChar hζ.pow_eq_one i) e
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp

theorem primitive_root_ne_one_of_lt (hζ : IsPrimitiveRoot ζ n) (hn : 1<n) : ζ ≠ 1 := by
  intro he
  have e : ζ^1=1 := by simp [he]
  rw [hζ.pow_eq_one_iff_dvd] at e
  exact (not_le_of_gt hn) (Nat.le_of_dvd Nat.one_pos e)

theorem chartPath_generates (hζ : IsPrimitiveRoot ζ n) (hn : 1<n) (i : Chart n)
    (w : R×R) (hw : w ∈ charCycleKernel (Binary.P n) (chartChar hζ.pow_eq_one i)) :
    ∃ r : R, w = pairScale r (chartPath hζ i) := by
  let χ := chartChar hζ.pow_eq_one i
  have hv : chartPath hζ i ∈ charCycleKernel (Binary.P n) χ := by
    exact charTrace_in_kernel _ _ _ ((chartChar_on_word hζ i i).2 rfl)
  have hz := sub_ne_zero.mpr (primitive_root_ne_one_of_lt hζ hn)
  rcases i with c|c
  · have hb : (chartChar hζ.pow_eq_one (Sum.inl c) (Binary.P n (FreeGroup.of 1))-1) ≠ 0 := by
      change chartChar hζ.pow_eq_one (Sum.inl c) (Binary.Y n)-1 ≠ 0
      rw [chartChar_slope_Y]
      exact hz
    refine ⟨w.1, char_cycle_generator_first _ _ hb _ ?_ hv w hw⟩
    exact charTrace_slope_fst_one _ _ _
  · have ha : (chartChar hζ.pow_eq_one (Sum.inr c) (Binary.P n (FreeGroup.of 0))-1) ≠ 0 := by
      change chartChar hζ.pow_eq_one (Sum.inr c) (Binary.X n)-1 ≠ 0
      rw [chartChar_vertical_X]
      exact hz
    refine ⟨w.2, char_cycle_generator_second _ _ ha _ ?_ hv w hw⟩
    exact charTrace_vertical_snd_one _ _ _

noncomputable def chartBasis (hζ : IsPrimitiveRoot ζ n) (i : Chart n) :
    R →+ (Chart n → R×R) := by
  classical
  exact
    { toFun := fun r j => if j=i then pairScale ((n : R)*r) (chartPath hζ i) else 0
      map_zero' := by
        funext j
        by_cases he : j=i <;> simp [he,pairScale]
      map_add' := by
        intro x y
        funext j
        by_cases he : j=i <;> simp [he,pairScale,mul_add,add_mul] }

noncomputable def chartTranslate (i : Chart n) (k : ℕ) : Binary.A n :=
  match i with
  | Sum.inl _ => Binary.Y n^k
  | Sum.inr _ => Binary.X n^k

theorem chartTranslate_eval (hζ : IsPrimitiveRoot ζ n) (i : Chart n) (k : ℕ) :
    chartChar hζ.pow_eq_one i (chartTranslate i k) = ζ^k := by
  rcases i with c|c <;> simp [chartTranslate,chartChar_slope_Y,chartChar_vertical_X]

theorem isolated_power_projection (hζ : IsPrimitiveRoot ζ n) (i : Chart n)
    (k : ℕ) :
    chartProjection hζ ((trace (Binary.P n) (chartWord i^n)).cost (chartTranslate i k)) =
      chartBasis hζ i (ζ^k) := by
  classical
  funext j
  change C (Binary.P n) (charEdgeEval (chartChar hζ.pow_eq_one j)) (chartTranslate i k)
      (chartWord i^n) = _
  rw [charPower_eval, domain_root_norm]
  · change _ = if j=i then pairScale ((n : R)*ζ^k) (chartPath hζ i) else 0
    by_cases he : j=i
    · subst j
      rw [if_pos rfl, if_pos ((chartChar_on_word hζ i i).2 rfl), chartTranslate_eval hζ i k]
      change pairScale (ζ^k*(n : R)) (chartPath hζ i) = pairScale ((n : R)*ζ^k) (chartPath hζ i)
      rw [mul_comm (ζ^k) (n : R)]
    · have hne : chartChar hζ.pow_eq_one j (Binary.P n (chartWord i)) ≠ 1 :=
        fun e => he ((chartChar_on_word hζ i j).mp e).symm
      rw [if_neg hne, if_neg he, mul_zero]
      exact Prod.ext (by simp [pairScale]) (by simp [pairScale])
  · rw [← map_pow, Binary.torsion, map_one]

theorem chartBasis_mem_projected_relations (hζ : IsPrimitiveRoot ζ n) (i : Chart n)
    (hgen : AddSubgroup.closure (Set.range fun k : ℕ => ζ^k) = ⊤)
    (r : R) :
    chartBasis hζ i r ∈
      (cycleRelations (Binary.P n) Binary.secW n).map (chartProjection hζ) := by
  let S := (cycleRelations (Binary.P n) Binary.secW n).map (chartProjection hζ)
  have hle : AddSubgroup.closure (Set.range fun k : ℕ => ζ^k) ≤ S.comap (chartBasis hζ i) := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨k,rfl⟩
    exact ⟨(trace (Binary.P n) (chartWord i^n)).cost (chartTranslate i k),
      all_power_rows_mem (Binary.P n) Binary.secW Binary.sec_proj n (chartWord i) (chartTranslate i k),
      isolated_power_projection hζ i k⟩
  apply hle
  rw [hgen]
  trivial

theorem graph_joint_saturation (hζ : IsPrimitiveRoot ζ n) (hn : 1<n)
    [Fintype (Chart n)]
    (hgen : AddSubgroup.closure (Set.range fun k : ℕ => ζ^k) = ⊤)
    (F : Chart n → R×R) :
    F ∈ (cycleRelations (Binary.P n) Binary.secW n).map (chartProjection hζ) ↔
      ∀ i, F i ∈ scaledCharKernel (Binary.P n) (chartChar hζ.pow_eq_one i) n := by
  classical
  constructor
  · rintro ⟨e,he,rfl⟩ i
    exact charRelation_in_scaledKernel _ _ Binary.sec_proj _ n Binary.torsion e he
  · intro hF
    have hex : ∀ i : Chart n, ∃ r : R, F i = pairScale ((n : R)*r) (chartPath hζ i) := by
      intro i
      obtain ⟨v,hv,he⟩ := hF i
      obtain ⟨r,hr⟩ := chartPath_generates hζ hn i v hv
      refine ⟨r,?_⟩
      change pairScale (n : R) v = F i at he
      rw [← he,hr]
      apply Prod.ext <;> simp [pairScale,mul_assoc]
    choose r hr using hex
    have he : F = ∑ i : Chart n, chartBasis hζ i (r i) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · change F j = if j=j then pairScale ((n : R)*r j) (chartPath hζ j) else 0
        rw [if_pos rfl]
        exact hr j
      · intro i _ hne
        change (if j=i then pairScale ((n : R)*r i) (chartPath hζ i) else 0) = 0
        simp [Ne.symm hne]
      · simp
    rw [he]
    apply AddSubgroup.sum_mem
    intro i _
    exact chartBasis_mem_projected_relations hζ i hgen (r i)

theorem analytic_graph_joint_saturation (hζ : IsPrimitiveRoot ζ n) (hn : 1<n)
    [Fintype (Chart n)]
    (hgen : AddSubgroup.closure (Set.range fun k : ℕ => ζ^k) = ⊤)
    (F : Chart n → R×R) :
    F ∈ (analyticRelationLattice n).map (chartProjection hζ) ↔
      ∀ i, F i ∈ scaledCharKernel (Binary.P n) (chartChar hζ.pow_eq_one i) n := by
  rw [analyticRelationLattice, ← cycleRelations_eq_allNormCycles (Binary.P n) Binary.secW Binary.sec_proj n]
  exact graph_joint_saturation hζ hn hgen F

noncomputable def chartCycleHom (hζ : IsPrimitiveRoot ζ n) (i : Chart n) :
    R →+ charCycleKernel (Binary.P n) (chartChar hζ.pow_eq_one i) where
  toFun r := ⟨pairScale r (chartPath hζ i),
    pairScale_kernel _ _ _ _ (charTrace_in_kernel _ _ _ ((chartChar_on_word hζ i i).2 rfl))⟩
  map_zero' := by
    apply Subtype.ext
    exact pairScale_zero _
  map_add' x y := by
    apply Subtype.ext
    apply Prod.ext <;> simp [pairScale,add_mul]

theorem chartCycleHom_injective (hζ : IsPrimitiveRoot ζ n) (i : Chart n) :
    Function.Injective (chartCycleHom hζ i) := by
  intro x y he
  have hv := congrArg Subtype.val he
  rcases i with c|c
  · have h := congrArg Prod.fst hv
    change x*(chartPath hζ (Sum.inl c) : R×R).1 = y*(chartPath hζ (Sum.inl c) : R×R).1 at h
    have hc : (chartPath hζ (Sum.inl c)).1 = 1 := charTrace_slope_fst_one _ _ _
    simpa [hc] using h
  · have h := congrArg Prod.snd hv
    change x*(chartPath hζ (Sum.inr c) : R×R).2 = y*(chartPath hζ (Sum.inr c) : R×R).2 at h
    have hc : (chartPath hζ (Sum.inr c)).2 = 1 := charTrace_vertical_snd_one _ _ _
    simpa [hc] using h

theorem chartCycleHom_surjective (hζ : IsPrimitiveRoot ζ n) (hn : 1<n) (i : Chart n) :
    Function.Surjective (chartCycleHom hζ i) := by
  intro v
  obtain ⟨r,hr⟩ := chartPath_generates hζ hn i v.val v.property
  exact ⟨r,Subtype.ext hr.symm⟩

noncomputable def chartCycleEquiv (hζ : IsPrimitiveRoot ζ n) (hn : 1<n) (i : Chart n) :
    R ≃+ charCycleKernel (Binary.P n) (chartChar hζ.pow_eq_one i) :=
  AddEquiv.ofBijective (chartCycleHom hζ i) ⟨chartCycleHom_injective hζ i,chartCycleHom_surjective hζ hn i⟩

#print axioms chartCycleEquiv

#print axioms analytic_graph_joint_saturation

end BurnsideRankTwo
