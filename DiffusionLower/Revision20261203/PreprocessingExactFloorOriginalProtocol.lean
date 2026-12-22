import DiffusionLower.Revision20261203.PreprocessingExactFloorOrdinaryAdapter
import DiffusionLower.Revision20261203.PreprocessingExactFloorAdmitted
import DiffusionLower.Revision20261203.PreprocessingExactFloorConstants

/-! Original-program version of the A.4 floor, with true physical iid
observations and no access to the latent tape used in the reduction. -/
open MeasureTheory ProbabilityTheory Set Real SqrtDiffusion
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2000000

variable {d N M : ℕ} {Ω Λ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

abbrev OriginalPrep (d N : ℕ) (Ω S : Type*) [MeasurableSpace Ω] [MeasurableSpace S] :=
  Algorithm (PairData d N × Ω) (PositiveQuery d) (Euc d) S
abbrev OriginalFresh (d N : ℕ) (S Λ : Type*) [MeasurableSpace S] [MeasurableSpace Λ] :=
  Algorithm ((PairData d N × S) × Λ) (PositiveQuery d) (Euc d) (Euc d)

def originalFreshCost (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ)
    (o : PositiveQuery d → Euc d) (p : (PairData d N × Ω) × Λ) : ℝ≥0∞ :=
  F.queryCount o ((p.1.1,A.result o p.1),p.2)

def originalTrainingLaw (kind : TrainingKind) (δ : ℝ) (P : Measure (Euc d)) (offline : Measure Ω) :
    Measure (PairData d N × Ω) :=
  (trainingLaw N (diffusionObservation kind δ P)).prod offline

instance originalTrainingLaw_probability (kind : TrainingKind) (δ : ℝ) (P : Measure (Euc d))
    [IsProbabilityMeasure P] (offline : Measure Ω) [IsProbabilityMeasure offline] :
    IsProbabilityMeasure (originalTrainingLaw (N:=N) kind δ P offline) := by
  unfold originalTrainingLaw
  infer_instance

def exactTrainingKindNoised (k : TrainingKind) : Bool :=
  match k with
  | .clean => false
  | .endpoint => true

theorem exactFloor_observed_kernel_eq (hM : 0<M) {B : ℝ} (hB : 0<B)
    (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ)
    (zPlus zMinus : Fin M → Euc d) (δ : ℝ) (noised : Bool) (u : Euc M) (hu : ∀ i, |u i|≤B)
    (fresh : Measure Λ) [IsProbabilityMeasure fresh] (s : TrainingRunState N M d Ω) :
    exactFamilySavedKernel (exactFloorLiftOffline A) (exactFloorLiftFresh F) zPlus zMinus B δ noised u fresh s =
      ambientConditionalOutput A F fresh (Field.ofPositive (trueSignedScore zPlus zMinus B u))
        (exactFloorObserved (trueTrainingSeed zPlus zMinus B δ noised u s)) := by
  let A' := exactFloorLiftOffline (M:=M) A
  let F' := exactFloorLiftFresh (M:=M) (Ω:=Ω) F
  let g := uncappedSignedOutput A' F' zPlus zMinus B δ noised u
  have hg : Measurable g := uncappedSignedOutput_measurable hM hB A' F' zPlus zMinus δ noised u hu
  change ((Kernel.id ×ₖ Kernel.const _ fresh).map g) s=_
  rw [Kernel.map_apply _ hg,Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,
    Measure.dirac_prod,Measure.map_map hg measurable_prodMk_left]
  unfold ambientConditionalOutput
  congr 1
  funext l
  let o := trueSignedScore zPlus zMinus B u
  have hOracle : (fun q : PositiveQuery d => Field.ofPositive o q.val.1 q.val.2)=o :=
    funext (Field.ofPositive_apply o)
  rw [hOracle]
  exact (exactFloor_lifts_real_counts_and_output A F o
    (trueTrainingSeed zPlus zMinus B δ noised u s) l).2.2

private theorem exactFloor_fixed_count_measurable {D Q V O : Type*}
    [MeasurableSpace D] [MeasurableSpace Q] [MeasurableSpace V] [MeasurableSpace O]
    (A : Algorithm D Q V O) {f : Q → V} (hf : Measurable f) :
    Measurable (A.queryCount f) := by
  classical
  apply Measurable.tsum
  intro i
  exact Measurable.ite (A.measurableSet_active' hf i) measurable_const measurable_const

theorem original_exact_score_floor_fresh_cost
    (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ) (kind : TrainingKind)
    (offline : Measure Ω) (fresh : Measure Λ)
    [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    {δ esc : ℝ} (hδ : 0<δ) (hδ1 : δ≤1) (hd : 1≤d)
    {B : ℝ} (hB : 0<B) (hM : 32≤M)
    (hBox : ENNReal.ofReal (exp (-(M:ℝ)/32))≤(stdGaussian (Euc M)) (gaussianCoordinateBox B))
    (hSize : (2*M:ℝ)≤(41/40:ℝ)^d) (hN : 8*N≤M) (hJ : 8*(d+1)≤M)
    {P q : ℝ≥0∞} {τ : ℝ} (_hτ : 0≤τ)
    (hDecode : (2*M:ℝ)*exp (-(d:ℝ)/8)≤1/(256*B))
    (hDebits : ENNReal.ofReal τ+P/(exactScoreOfflineCap M d:ℝ≥0∞)≤ENNReal.ofReal (1/(1024*B)))
    (hOff : ∀ I : Input d d δ esc, I∈revisedBothScoresClass d d δ esc 3072 →
      (∫⁻ p, A.queryCount I.positiveOracle p ∂originalTrainingLaw kind δ I.prior offline)≤P)
    (hOn : ∀ I : Input d d δ esc, I∈revisedBothScoresClass d d δ esc 3072 →
      (∫⁻ p, originalFreshCost A F I.positiveOracle p ∂(originalTrainingLaw kind δ I.prior offline).prod fresh)≤q)
    (hAcc : ∀ I : Input d d δ esc, I∈revisedBothScoresClass d d δ esc 3072 →
      (∫ p, ambientConditionalLoss false A F fresh I p ∂originalTrainingLaw kind δ I.prior offline)≤τ) :
    ENNReal.ofReal (1/(1024*B))≤q := by
  let m : 0<M := by omega
  obtain ⟨zPlus,zMinus,hNorm,hSep⟩ := exact_score_centers (by omega : 0<d) hδ hSize
  let A' := exactFloorLiftOffline (M:=M) A
  let F' := exactFloorLiftFresh (M:=M) (Ω:=Ω) F
  let noised := exactTrainingKindNoised kind
  let ν := exactFloorStartLaw N M d offline
  let _ : IsProbabilityMeasure ν := exactFloorStartLaw_probability m offline
  let j₀ : Fin M × Bool := (⟨0,m⟩,false)
  apply exact_score_floor_positive_fresh_cost hB hM hDecode hDebits
  apply exact_score_fresh_query_floor m hB hBox A' F' zPlus zMinus j₀ hδ noised hSep ν fresh hN hJ
  · intro u hu
    let I := exactFloorOriginalInput (esc:=esc) hd m hB hδ hδ1 zPlus zMinus hNorm u hu
    have hI := exactFloorOriginalInput_regular (esc:=esc) hd m hB hδ hδ1 zPlus zMinus hNorm u hu
    let f := trueSignedScore zPlus zMinus B u
    let observe : TrainingRunState N M d Ω → PairData d N × Ω :=
      fun s => exactFloorObserved (trueTrainingSeed zPlus zMinus B δ noised u s)
    have hObs : Measurable observe :=
      exactFloorObserved_measurable.comp (trueTrainingSeed_measurable _ _ _ _ _ _)
    have hLaw : ν.map observe=originalTrainingLaw kind δ I.prior offline := by
      have H := exactFloorStart_observed_law (N:=N) m hB zPlus zMinus δ noised u hu offline
      cases kind <;> exact H
    have hO : I.positiveOracle=f := exactFloorOriginalInput_positive_eq hd m hB hδ hδ1 _ _ _ _ _
    have hCost : Measurable (A.queryCount f) := exactFloor_fixed_count_measurable A
      (trueSignedScore_measurable m hB zPlus zMinus u hu)
    have HM := lintegral_map (μ:=ν) hCost hObs
    rw [hLaw] at HM
    have hObsRun (s : TrainingRunState N M d Ω) :
        exactFamilyOfflineCost A' zPlus zMinus B δ noised u s=A.queryCount f (observe s) := by
      unfold exactFamilyOfflineCost A'
      exact pullbackAlgorithmSeed_count _ _ _ _ _
    change (∫⁻ s, exactFamilyOfflineCost A' zPlus zMinus B δ noised u s ∂ν)≤P
    simp_rw [hObsRun]
    rw [← HM,← hO]
    exact hOff I hI
  · intro u hu
    let I := exactFloorOriginalInput (esc:=esc) hd m hB hδ hδ1 zPlus zMinus hNorm u hu
    have hI := exactFloorOriginalInput_regular (esc:=esc) hd m hB hδ hδ1 zPlus zMinus hNorm u hu
    let f := trueSignedScore zPlus zMinus B u
    let observe : TrainingRunState N M d Ω → PairData d N × Ω :=
      fun s => exactFloorObserved (trueTrainingSeed zPlus zMinus B δ noised u s)
    have hObs : Measurable observe :=
      exactFloorObserved_measurable.comp (trueTrainingSeed_measurable _ _ _ _ _ _)
    have hLaw : ν.map observe=originalTrainingLaw kind δ I.prior offline := by
      have H := exactFloorStart_observed_law (N:=N) m hB zPlus zMinus δ noised u hu offline
      cases kind <;> exact H
    have hOf : I.positiveOracle=f := exactFloorOriginalInput_positive_eq hd m hB hδ hδ1 _ _ _ _ _
    let e : TrainingRunState N M d Ω × Λ → (PairData d N × Ω) × Λ := Prod.map observe id
    have he : Measurable e := hObs.prodMap measurable_id
    have hMap : (ν.prod fresh).map e=(originalTrainingLaw kind δ I.prior offline).prod fresh := by
      unfold e
      rw [← Measure.map_prod_map _ _ hObs measurable_id,Measure.map_id,hLaw]
    have hf := trueSignedScore_measurable m hB zPlus zMinus u hu
    have hCost : Measurable (originalFreshCost A F f) := by
      let g : (PairData d N × Ω) × Λ → (PairData d N × S) × Λ :=
        fun p => ((p.1.1,A.result f p.1),p.2)
      have hg : Measurable g :=
        ((measurable_fst.prodMk (A.measurable_result' hf)).comp measurable_fst).prodMk measurable_snd
      exact (exactFloor_fixed_count_measurable F hf).comp hg
    have HM := lintegral_map (μ:=ν.prod fresh) hCost he
    rw [hMap] at HM
    have hObsRun (s : TrainingRunState N M d Ω × Λ) :
        exactFamilyFreshCost A' F' zPlus zMinus B δ noised u s=originalFreshCost A F f (e s) :=
      (exactFloor_lifts_real_counts_and_output A F f (trueTrainingSeed zPlus zMinus B δ noised u s.1) s.2).2.1
    change (∫⁻ s, exactFamilyFreshCost A' F' zPlus zMinus B δ noised u s ∂ν.prod fresh)≤q
    simp_rw [hObsRun]
    rw [← HM,← hOf]
    exact hOn I hI
  · intro u hu
    let I := exactFloorOriginalInput (esc:=esc) hd m hB hδ hδ1 zPlus zMinus hNorm u hu
    have hI := exactFloorOriginalInput_regular (esc:=esc) hd m hB hδ hδ1 zPlus zMinus hNorm u hu
    let f := trueSignedScore zPlus zMinus B u
    let observe : TrainingRunState N M d Ω → PairData d N × Ω :=
      fun s => exactFloorObserved (trueTrainingSeed zPlus zMinus B δ noised u s)
    have hObs : Measurable observe :=
      exactFloorObserved_measurable.comp (trueTrainingSeed_measurable _ _ _ _ _ _)
    have hLaw : ν.map observe=originalTrainingLaw kind δ I.prior offline := by
      have H := exactFloorStart_observed_law (N:=N) m hB zPlus zMinus δ noised u hu offline
      cases kind <;> exact H
    let tv := ambientConditionalLoss false A F fresh I
    let _ : IsProbabilityMeasure (originalTrainingLaw kind δ I.prior offline : Measure (PairData d N × Ω)) := inferInstance
    have ht : Integrable tv (originalTrainingLaw kind δ I.prior offline) :=
      ambientConditionalLoss_integrable false A F fresh I _
    have hTV0 (s : PairData d N × Ω) : 0≤tv s := by
      let K := ambientConditionalOutputKernel A F fresh I.field I.field_ok.1
      let _ : IsMarkovKernel K := ambientConditionalOutputKernel_markov A F fresh _ _
      change 0≤totalVariationDistance I.target (K s)
      exact totalVariationDistance_nonneg _ _
    have hMeas : AEMeasurable (fun p => ENNReal.ofReal (tv p)) (ν.map observe) :=
      hLaw.symm ▸ ht.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hMap := lintegral_map' hMeas hObs.aemeasurable
    rw [hLaw,← ofReal_integral_eq_lintegral_ofReal ht (Filter.Eventually.of_forall hTV0)] at hMap
    let _ := signedPair_probability m zPlus zMinus hB u.ofLp hu
    let _ := isProbabilityMeasure_smoothed (signedPairPrior zPlus zMinus B u.ofLp) δ
    let _ := exactFamilySavedKernel_markov m hB A' F' zPlus zMinus δ noised u hu fresh
    have hEq (s : TrainingRunState N M d Ω) :
        totalVariationDistance (smoothed (signedPairPrior zPlus zMinus B u.ofLp) δ)
          (exactFamilySavedKernel A' F' zPlus zMinus B δ noised u fresh s)=tv (observe s) := by
      let R := exactFamilySavedKernel A' F' zPlus zMinus B δ noised u fresh s
      let K := ambientConditionalOutputKernel A F fresh I.field I.field_ok.1
      let _ : IsMarkovKernel K := ambientConditionalOutputKernel_markov A F fresh _ _
      have hRq : R=K (observe s) :=
        exactFloor_observed_kernel_eq m hB A F zPlus zMinus δ noised u hu fresh s
      have hCV (Q T : Measure (Euc d)) [IsProbabilityMeasure Q] [IsProbabilityMeasure T] (h : Q=T) :
          totalVariationDistance I.target Q=totalVariationDistance I.target T := by subst T; rfl
      exact hCV R (K (observe s)) hRq
    change (∫⁻ s, ENNReal.ofReal (totalVariationDistance (smoothed (signedPairPrior zPlus zMinus B u.ofLp) δ)
      (exactFamilySavedKernel A' F' zPlus zMinus B δ noised u fresh s)) ∂ν)≤_
    simp_rw [hEq]
    rw [← hMap]
    exact ENNReal.ofReal_le_ofReal (hAcc I hI)

end
end DiffusionLower.Revision20261203
