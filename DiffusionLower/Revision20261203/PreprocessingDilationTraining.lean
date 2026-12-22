import DiffusionLower.Revision20261203.PreprocessingDilationAlgorithm
import DiffusionLower.Revision20261203.PreprocessingLabeledDataExposure
import SqrtDiffusion.Probability.TotalVariation
import SqrtDiffusion.Probability.HellingerContraction

/-! Deterministic normalization of the actually observed dataset and
the sampler's physical output, without changing its stored state or
the number of offline/fresh score queries. -/
open MeasureTheory ProbabilityTheory SqrtDiffusion
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2300000

variable {Ω Ω' Q R O : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace Q] [MeasurableSpace R] [MeasurableSpace O]

def pullbackAlgorithmSeed (A : Algorithm Ω Q R O) (g : Ω' → Ω) (hg : Measurable g) :
    Algorithm Ω' Q R O where
  query n u h := A.query n (g u) h
  stop n u h := A.stop n (g u) h
  out n u h := A.out n (g u) h
  measurable_query n := (A.measurable_query n).comp ((hg.comp measurable_fst).prodMk measurable_snd)
  measurable_stop n := (A.measurable_stop n).comp ((hg.comp measurable_fst).prodMk measurable_snd)
  measurable_out n := (A.measurable_out n).comp ((hg.comp measurable_fst).prodMk measurable_snd)

theorem pullbackAlgorithmSeed_transcript (A : Algorithm Ω Q R O) (g : Ω' → Ω) (hg : Measurable g)
    (f : Q → R) (u : Ω') (n : ℕ) :
    (pullbackAlgorithmSeed A g hg).transcript f u n=A.transcript f (g u) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Algorithm.transcript_succ,Algorithm.transcript_succ]
    generalize (pullbackAlgorithmSeed A g hg).transcript f u n = tr at ih ⊢
    rw [ih]
    rfl

theorem pullbackAlgorithmSeed_stopped (A : Algorithm Ω Q R O) (g : Ω' → Ω) (hg : Measurable g)
    (f : Q → R) (u : Ω') (n : ℕ) :
    (pullbackAlgorithmSeed A g hg).stopped f u n=A.stopped f (g u) n := by
  unfold Algorithm.stopped
  rw [pullbackAlgorithmSeed_transcript]
  rfl

theorem pullbackAlgorithmSeed_count (A : Algorithm Ω Q R O) (g : Ω' → Ω) (hg : Measurable g)
    (f : Q → R) (u : Ω') :
    (pullbackAlgorithmSeed A g hg).queryCount f u=A.queryCount f (g u) := by
  classical
  unfold Algorithm.queryCount
  apply tsum_congr
  intro n
  have h : (pullbackAlgorithmSeed A g hg).Active f u n ↔ A.Active f (g u) n := by
    simp only [Algorithm.Active,pullbackAlgorithmSeed_stopped]
  by_cases H : (pullbackAlgorithmSeed A g hg).Active f u n
  · rw [ite_eq_left H,ite_eq_left (h.1 H)]
  · rw [ite_eq_right H,ite_eq_right (fun e => H (h.2 e))]

theorem pullbackAlgorithmSeed_result (A : Algorithm Ω Q R O) (g : Ω' → Ω) (hg : Measurable g)
    (f : Q → R) (u : Ω') :
    (pullbackAlgorithmSeed A g hg).result f u=A.result f (g u) := by
  classical
  have hH : (pullbackAlgorithmSeed A g hg).Halts f u ↔ A.Halts f (g u) := by
    simp only [Algorithm.Halts,pullbackAlgorithmSeed_stopped]
  have hT : (pullbackAlgorithmSeed A g hg).haltTime f u=A.haltTime f (g u) := by
    by_cases h : A.Halts f (g u)
    · rw [Algorithm.haltTime,dite_eq_left (hH.2 h),Algorithm.haltTime,dite_eq_left h]
      apply Nat.find_congr'
      intro n
      rw [pullbackAlgorithmSeed_stopped]
    · simp [Algorithm.haltTime,h,show ¬(pullbackAlgorithmSeed A g hg).Halts f u from fun e => h (hH.1 e)]
  unfold Algorithm.result
  rw [hT,pullbackAlgorithmSeed_transcript]
  rfl

variable {d N : ℕ} {δ : ℝ}

def physicalDataset (δ : ℝ) (D : Fin N → Euc d) : Fin N → Euc d :=
  physicalPosition δ ∘ D

theorem physicalDataset_measurable : Measurable (physicalDataset (N:=N) (d:=d) δ) := by
  apply Measurable.of_eval
  intro i
  exact physicalPosition_measurable.comp (measurable_pi_apply i)

theorem native_positive_normalized_feed (hδ : 0<δ)
    (μ : Measure (Euc d)) [IsProbabilityMeasure μ] {t : ℝ} (ht : 0≤t) :
    (smoothed μ t).map (physicalPosition δ) =
      smoothed (Cloud.dilate (Real.sqrt δ) μ) (δ*t) := by
  by_cases ht0 : t=0
  · subst t
    rw [mul_zero]
    have hZero (ν : Measure (Euc d)) [IsProbabilityMeasure ν] : smoothed ν 0=ν := by
      unfold smoothed
      simp only [Real.sqrt_zero,zero_smul,add_zero,Measure.map_fst_prod,measure_univ,one_smul]
    let _ : IsProbabilityMeasure (Cloud.dilate (Real.sqrt δ) μ) :=
      (Measure.isProbabilityMeasure_map_iff (physicalPosition_measurable (δ:=δ)).aemeasurable).2 inferInstance
    rw [hZero μ,hZero _]
    rfl
  · have ht' : 0<t := lt_of_le_of_ne ht (Ne.symm ht0)
    rw [Cloud.smoothed_dilate (Real.sqrt_pos.2 hδ) (mul_pos hδ ht'),
      Real.sq_sqrt hδ.le,show δ*t/δ=t by field_simp [hδ.ne']]
    rfl

theorem actual_iid_normalize_physical_training (hδ : 0<δ)
    (μ : Measure (Euc d)) [IsProbabilityMeasure μ] (t : Fin N → ℝ) (hT : ∀ i, 0≤t i) :
    (Measure.pi (fun i => smoothed μ (t i))).map (physicalDataset δ)=
      Measure.pi (fun i => smoothed (Cloud.dilate (Real.sqrt δ) μ) (δ*t i)) := by
  let _ (i : Fin N) : IsProbabilityMeasure (smoothed μ (t i)) := isProbabilityMeasure_smoothed _ _
  let _ (i : Fin N) : IsProbabilityMeasure ((smoothed μ (t i)).map (physicalPosition δ)) :=
    (Measure.isProbabilityMeasure_map_iff physicalPosition_measurable.aemeasurable).2 inferInstance
  have H := Measure.pi_map_pi (μ:=fun i => smoothed μ (t i))
    (f:=fun _ => physicalPosition δ) (fun _ => physicalPosition_measurable.aemeasurable)
  simp_rw [native_positive_normalized_feed hδ μ (hT _)] at H
  exact H

theorem physical_accuracy_implies_native_accuracy (hδ : 0<δ)
    (P Q : Measure (Euc d)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    let V := smoothed (Cloud.dilate (Real.sqrt δ) P) δ
    let pd : IsProbabilityMeasure (Cloud.dilate (Real.sqrt δ) P) :=
      (Measure.isProbabilityMeasure_map_iff (physicalPosition_measurable (δ:=δ)).aemeasurable).2 inferInstance
    let pv : IsProbabilityMeasure V := @isProbabilityMeasure_smoothed d _ pd _
    let pn : IsProbabilityMeasure (smoothed P 1) := isProbabilityMeasure_smoothed _ _
    let pq : IsProbabilityMeasure (Q.map (nativePosition δ)) :=
      (Measure.isProbabilityMeasure_map_iff nativePosition_measurable.aemeasurable).2 inferInstance
    @totalVariationDistance (Euc d) _ (smoothed P 1) (Q.map (nativePosition δ)) pn pq ≤
      @totalVariationDistance (Euc d) _ V Q pv _ ∧
    Real.sqrt (@squaredHellinger (Euc d) _ (smoothed P 1) (Q.map (nativePosition δ)) pn pq) ≤
      Real.sqrt (@squaredHellinger (Euc d) _ V Q pv _) := by
  intro V pd pv pn pq
  let _ := pd
  let _ := pv
  let _ := pn
  let _ := pq
  have hTV := totalVariationDistance_map_le V Q (nativePosition δ) nativePosition_measurable
  have hH := squaredHellinger_map_le V Q (nativePosition δ) nativePosition_measurable
  have hE : V.map (nativePosition δ)=smoothed P 1 := native_target_from_physical hδ P
  simpa only [hE] using And.intro hTV (Real.sqrt_le_sqrt hH)

theorem physical_accuracy_eq_native_accuracy (hδ : 0<δ)
    (P Q : Measure (Euc d)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    let V := smoothed (Cloud.dilate (Real.sqrt δ) P) δ
    let pd : IsProbabilityMeasure (Cloud.dilate (Real.sqrt δ) P) :=
      (Measure.isProbabilityMeasure_map_iff (physicalPosition_measurable (δ:=δ)).aemeasurable).2 inferInstance
    let pv : IsProbabilityMeasure V := @isProbabilityMeasure_smoothed d _ pd _
    let pn : IsProbabilityMeasure (smoothed P 1) := isProbabilityMeasure_smoothed _ _
    let pq : IsProbabilityMeasure (Q.map (nativePosition δ)) :=
      (Measure.isProbabilityMeasure_map_iff nativePosition_measurable.aemeasurable).2 inferInstance
    @totalVariationDistance (Euc d) _ (smoothed P 1) (Q.map (nativePosition δ)) pn pq =
      @totalVariationDistance (Euc d) _ V Q pv _ ∧
    Real.sqrt (@squaredHellinger (Euc d) _ (smoothed P 1) (Q.map (nativePosition δ)) pn pq) =
      Real.sqrt (@squaredHellinger (Euc d) _ V Q pv _) := by
  intro V pd pv pn pq
  let _ := pd
  let _ := pv
  let _ := pn
  let _ := pq
  have hPos (x : Euc d) : physicalPosition δ (nativePosition δ x)=x := by
    simp [nativePosition,physicalPosition,smul_smul,(Real.sqrt_pos.2 hδ).ne']
  have hMap (ν : Measure (Euc d)) :
      (ν.map (nativePosition δ)).map (physicalPosition δ)=ν := by
    rw [Measure.map_map physicalPosition_measurable nativePosition_measurable]
    have he : (physicalPosition δ : Euc d → Euc d) ∘ nativePosition δ=id := funext hPos
    rw [he,Measure.map_id]
  have hT : (smoothed P 1).map (physicalPosition δ)=V := by
    rw [← native_target_from_physical hδ P,hMap]
  have hd := physical_accuracy_implies_native_accuracy hδ P Q
  have hRt := totalVariationDistance_map_le (smoothed P 1) (Q.map (nativePosition δ))
    (physicalPosition δ) physicalPosition_measurable
  have hRh := squaredHellinger_map_le (smoothed P 1) (Q.map (nativePosition δ))
    (physicalPosition δ) physicalPosition_measurable
  simp only [hT,hMap] at hRt hRh
  exact ⟨le_antisymm hd.1 hRt,le_antisymm hd.2 (Real.sqrt_le_sqrt hRh)⟩

end
end DiffusionLower.Revision20261203
