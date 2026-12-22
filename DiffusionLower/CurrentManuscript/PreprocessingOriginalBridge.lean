import DiffusionLower.Revision20261203.PreprocessingLabeledOriginalKernels
import DiffusionLower.CurrentManuscript.PreprocessingCalibratedInputs

/-! The physical finite moderate lower bound applies to a uniform
original sampler. Conditional accuracy and costs are averaged over the
genuine iid observed histories and its complete saved state. -/
open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203
noncomputable section
set_option maxHeartbeats 4600000

open Dense.Revised (κ cloudCount A₀)
variable {m r N : ℕ} {Ω Λ S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

private theorem original_cost_over_books {B U V : Type*}
    [MeasurableSpace B] [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure B) (σ : Measure U) (η : Measure V)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure σ] [IsProbabilityMeasure η]
    (g : (B × U) × V → ℝ≥0∞) (hg : Measurable g)
    {q : ℝ≥0∞}
    (h : ∀ᵐ b ∂μ, (∫⁻ p : U × V, g ((b,p.1),p.2) ∂(σ.prod η))≤q) :
    (∫⁻ p, g p ∂((μ.prod σ).prod η))≤q := by
  rw [lintegral_prod _ hg.aemeasurable]
  let G : B × U → ℝ≥0∞ := fun p => ∫⁻ v, g (p,v) ∂η
  have hG : Measurable G := Measurable.lintegral_prod_right' hg
  apply paid_over_hard_family_from_per_instance μ σ G hG
  filter_upwards [h] with b hb
  let f : U × V → ℝ≥0∞ := fun p => g ((b,p.1),p.2)
  have hf : Measurable f := hg.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  rw [lintegral_prod _ hf.aemeasurable] at hb
  exact hb

private theorem calibrated_fixed_count_measurable {D Q V O : Type*}
    [MeasurableSpace D] [MeasurableSpace Q] [MeasurableSpace V] [MeasurableSpace O]
    (A : Algorithm D Q V O) {f : Q → V} (hf : Measurable f) :
    Measurable (A.queryCount f) := by
  classical
  apply Measurable.tsum
  intro i
  exact Measurable.ite (A.measurableSet_active' hf i) measurable_const measurable_const

private theorem metrics_for_equal_laws {d : ℕ} (useH : Bool)
    (P Q R T : Measure (Euc d)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] [IsProbabilityMeasure T] (h : P=R) (h' : Q=T) :
    (if useH then sqrt (squaredHellinger P Q) else totalVariationDistance P Q)=
      (if useH then sqrt (squaredHellinger R T) else totalVariationDistance R T) := by
  subst R
  subst T
  rfl

theorem current_labeled_calibrated_original_protocol_lower
    (useH : Bool) (A : OriginalPrep (r+m) N Ω S) (F : OriginalFresh (r+m) N S Λ)
    (kind : TrainingKind) (offline : Measure Ω) (fresh : Measure Λ)
    [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    {δ u esc escInternal : ℝ} (hδ : 0<δ) (_hδ1 : δ≤1)
    (H : LabeledModerateFiniteBounds m r u escInternal)
    (hCloud : 8*log 2≤κ*(m:ℝ)) (hK : 1≤calibratedModerateK m u escInternal)
    (hInputs : ∀ (c : CalibratedLabel m → Euc r), CalibratedLabeledCenterGeometry m r c →
      ∀ᵐ books ∂calibratedModerateBooks m u, ∃ W : Input (r+m) ((r+m:ℕ):ℝ) δ esc,
        W.prior=Cloud.dilate (sqrt δ) (ambientLabeledDensePrior c books (labeledModerateMass u)) ∧
        W.field=Cloud.dilateField (sqrt δ) (fixedGateDenseRawField c books labeledAbsT (labeledModerateMass u)
          (calibratedModerateK m u escInternal) (calibratedModerateE m u escInternal)) ∧
        W∈allTimeBothScoresClass (r+m) ((r+m:ℕ):ℝ) δ esc labeledBothScoreC ∧
        IsSmoothField (r+m) (exactScore W.prior))
    {P q : ℝ≥0∞} (hBudget : (N:ℝ≥0∞)+P≤ENNReal.ofReal (exp (labeledAbsRate*(r+m:ℕ))))
    (hOff : ∀ I : Input (r+m) ((r+m:ℕ):ℝ) δ esc, I∈allTimeBothScoresClass (r+m) ((r+m:ℕ):ℝ) δ esc labeledBothScoreC →
      IsSmoothField (r+m) (exactScore I.prior) →
      (∫⁻ p, A.queryCount I.positiveOracle p ∂originalTrainingLaw kind δ I.prior offline)≤P)
    (hOn : ∀ I : Input (r+m) ((r+m:ℕ):ℝ) δ esc, I∈allTimeBothScoresClass (r+m) ((r+m:ℕ):ℝ) δ esc labeledBothScoreC →
      IsSmoothField (r+m) (exactScore I.prior) →
      (∫⁻ p, originalFreshCost A F I.positiveOracle p ∂(originalTrainingLaw kind δ I.prior offline).prod fresh)≤q)
    (hAcc : ∀ I : Input (r+m) ((r+m:ℕ):ℝ) δ esc, I∈allTimeBothScoresClass (r+m) ((r+m:ℕ):ℝ) δ esc labeledBothScoreC →
      IsSmoothField (r+m) (exactScore I.prior) →
      (∫ p, ambientConditionalLoss useH A F fresh I p ∂originalTrainingLaw kind δ I.prior offline)≤
        (if useH then sqrt u else u)) :
    ENNReal.ofReal ((m:ℝ)*escInternal^2/(147456*A₀*u))≤q := by
  classical
  obtain ⟨c,hC⟩ := calibratedLabeledCenterGeometry_exists H
  let X := CalibratedDenseBooks m
  let U := CalibratedDenseSeed m r N Ω
  let μ := calibratedModerateBooks m u
  let σ := labeledOriginalSeedLaw (m:=m) (r:=r) (N:=N) u offline
  let ν := μ.prod σ
  let _ : IsProbabilityMeasure μ := calibratedModerateBooks_probability H
  let _ : IsProbabilityMeasure σ := labeledOriginalSeedLaw_probability H offline
  let observe := labeledOriginalObserve (N:=N) (Ω:=Ω) δ kind c
  let off := calibratedOriginalOffCount A kind c δ u escInternal
  let on := calibratedOriginalFreshCount A F kind c δ u escInternal
  let K := calibratedOriginalTargetKernel (N:=N) (Ω:=Ω) hδ H c
  let Q := calibratedOriginalOutputKernel A F kind c fresh hδ H
  let loss : X × U → ℝ := fun p =>
    if useH then sqrt (squaredHellinger (K p) (Q p)) else totalVariationDistance (K p) (Q p)
  have hI : Integrable loss ν := by
    cases useH
    · exact integrable_conditional_TV_kernel ν K Q
    · exact integrable_conditional_ordinary_Hellinger_kernel ν K Q
  have hSlice : ∀ᵐ b ∂μ,
      (∫⁻ s : U, off (b,s) ∂σ)≤P ∧
      (∫⁻ s : U × Λ, on ((b,s.1),s.2) ∂(σ.prod fresh))≤q ∧
      (∫ s : U, loss (b,s) ∂σ)≤(if useH then sqrt u else u) := by
    filter_upwards [hInputs c hC] with
      b ⟨J,hP0,hField0,hClass0,hSmooth0⟩
    let W : Input (r+m) ((r+m:ℕ):ℝ) δ esc :=
      ⟨J.prior,J.field,by simpa only [Nat.cast_add] using J.prior_ok,J.field_ok⟩
    have hSmooth : IsSmoothField (r+m) (exactScore W.prior) := hSmooth0
    have hP : W.prior=labeledOriginalPrior δ u c b := hP0
    have hClass : W∈allTimeBothScoresClass (r+m) ((r+m:ℕ):ℝ) δ esc labeledBothScoreC := by
      simpa only [allTimeBothScoresClass,Set.mem_ofPred_eq,W,Nat.cast_add] using hClass0
    have hField : W.field=Cloud.dilateField (sqrt δ)
      (fixedGateDenseRawField c b labeledAbsT (labeledModerateMass u) (calibratedModerateK m u escInternal)
        (calibratedModerateE m u escInternal)) := hField0
    let Obs := originalTrainingLaw (N:=N) kind δ W.prior offline
    have hMeas : Measurable (fun s : U => observe (b,s)) :=
      (labeledOriginalObserve_measurable δ kind c).comp (measurable_const.prodMk measurable_id)
    have hLaw : σ.map (fun s : U => observe (b,s))=Obs := by
      change σ.map (fun s : U => observe (b,s))=originalTrainingLaw kind δ W.prior offline
      rw [hP]
      exact labeledOriginalObserve_law hδ H kind offline c b
    have hOracle : W.positiveOracle=labeledOriginalOracle δ u escInternal c b := by
      funext z
      change W.field z.val.1 z.val.2=_
      rw [hField]
      rfl
    have hW : Measurable W.positiveOracle := W.field_ok.1.comp
      (measurable_subtype_coe : Measurable (Subtype.val : PositiveQuery (r+m) → Query (r+m)))
    have hOC : Measurable (A.queryCount W.positiveOracle) := calibrated_fixed_count_measurable A hW
    have hON : Measurable (originalFreshCost A F W.positiveOracle) := by
      let g : (PairData (r+m) N × Ω) × Λ → (PairData (r+m) N × S) × Λ :=
        fun p => ((p.1.1,A.result W.positiveOracle p.1),p.2)
      have hg : Measurable g :=
        ((measurable_fst.prodMk (A.measurable_result' hW)).comp measurable_fst).prodMk measurable_snd
      have hf : Measurable (F.queryCount W.positiveOracle) := calibrated_fixed_count_measurable F hW
      exact hf.comp hg
    have hT (s : U) : off (b,s)=A.queryCount W.positiveOracle (observe (b,s)) := by
      unfold off calibratedOriginalOffCount
      rw [hOracle]
    have hF (s : U × Λ) : on ((b,s.1),s.2)=
        originalFreshCost A F W.positiveOracle (observe (b,s.1),s.2) := by
      unfold on calibratedOriginalFreshCount
      rw [hOracle]
    have hLoss (s : U) : loss (b,s)=ambientConditionalLoss useH A F fresh W (observe (b,s)) := by
      let T := ambientConditionalOutputKernel A F fresh W.field W.field_ok.1
      let _ : IsMarkovKernel T := ambientConditionalOutputKernel_markov A F fresh W.field W.field_ok.1
      have hK' : K (b,s)=W.target := by
        change smoothed (labeledOriginalPrior δ u c b) δ=smoothed W.prior δ
        exact congrArg (fun P => smoothed P δ) hP.symm
      have hQ' : Q (b,s)=T (observe (b,s)) := by
        change fresh.map (fun z => calibratedOriginalFreshOut A F kind c δ u escInternal ((b,s),z))=
          ambientConditionalOutput A F fresh W.field (observe (b,s))
        unfold ambientConditionalOutput
        congr 1
        funext z
        unfold calibratedOriginalFreshOut calibratedOriginalFreshArgs observe
        change F.result (labeledOriginalOracle δ u escInternal c b)
          (((labeledOriginalObserve δ kind c (b,s)).1,A.result (labeledOriginalOracle δ u escInternal c b)
            (labeledOriginalObserve δ kind c (b,s))),z)=_
        rw [← hOracle]
        rfl
      exact metrics_for_equal_laws useH _ _ _ _ hK' hQ'
    refine ⟨?_,?_,?_⟩
    · simp_rw [hT]
      rw [← lintegral_map hOC hMeas,hLaw]
      exact hOff W hClass hSmooth
    · simp_rw [hF]
      let g : U × Λ → (PairData (r+m) N × Ω) × Λ := Prod.map (fun s => observe (b,s)) id
      have hg : Measurable g := hMeas.prodMap measurable_id
      have hMap : (σ.prod fresh).map g=Obs.prod fresh := by
        unfold g
        rw [← Measure.map_prod_map _ _ hMeas measurable_id,Measure.map_id,hLaw]
      change (∫⁻ s, originalFreshCost A F W.positiveOracle (g s) ∂(σ.prod fresh))≤q
      rw [← lintegral_map hON hg,hMap]
      exact hOn W hClass hSmooth
    · simp_rw [hLoss]
      have hA : AEStronglyMeasurable (ambientConditionalLoss useH A F fresh W) Obs :=
        (ambientConditionalLoss_integrable useH A F fresh W Obs).aestronglyMeasurable
      rw [← integral_map hMeas.aemeasurable (hLaw.symm ▸ hA),hLaw]
      exact hAcc W hClass hSmooth
  have hOff' : (∫⁻ p, off p ∂ν)≤P :=
    paid_over_hard_family_from_per_instance μ σ off
      (calibratedOriginalOffCount_measurable A kind c hδ H) (hSlice.mono (fun _ h => h.1))
  have hOn' : (∫⁻ p, on p ∂(ν.prod fresh))≤q :=
    original_cost_over_books μ σ fresh on
      (calibratedOriginalFreshCount_measurable A F kind c hδ H) (hSlice.mono (fun _ h => h.2.1))
  have hAcc' : (∫ p, loss p ∂ν)≤(if useH then sqrt u else u) :=
    expectation_over_hard_family_from_per_instance μ σ loss hI (hSlice.mono (fun _ h => h.2.2))
  have hLow : ENNReal.ofReal ((m:ℝ)*escInternal^2/(147456*A₀*u))≤∫⁻ s, on s ∂(ν.prod fresh) := by
    refine actual_labeled_calibrated_physical_conditional_fresh_lower A F hδ offline fresh
      (fun _ => labeledNormalizedTrainingTime kind) H hCloud hK c hC hBudget hOff' ?_
    cases useH
    · exact Or.inl ⟨hI,hAcc'⟩
    · exact Or.inr ⟨hI,hAcc'⟩
  exact hLow.trans hOn'

end
end DiffusionLower.CurrentManuscript
