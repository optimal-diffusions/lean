import DiffusionLower.Revision20261203.PreprocessingPhysicalTwoPhaseAdapter
import DiffusionLower.Revision20261203.PreprocessingLabeledModerateEndpoint

/-! Physical finite moderate conditional lower bound. The actual score
is read at every positive query time and both adaptive programs are
unchanged in original physical coordinates. -/
open MeasureTheory ProbabilityTheory Set SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 4600000

variable {I Ω Λ S : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace Ω]
  [MeasurableSpace Λ] [MeasurableSpace S]
variable {r m M N : ℕ}

theorem actual_labeled_moderate_physical_conditional_fresh_lower
    (A : Algorithm ((Fin N → Euc (r+m)) × Ω) (PositiveQuery (r+m)) (Euc (r+m)) S)
    (F : Algorithm (((Fin N → Euc (r+m)) × S) × Λ) (PositiveQuery (r+m)) (Euc (r+m)) (Euc (r+m)))
    {δ : ℝ} (hδ : 0<δ)
    (offline : Measure Ω) (fresh : Measure Λ)
    [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    (time : Fin N → ℝ) (c : I → Euc r) (hm : 0<m) (hM : 1≤M)
    {β K A₀ T b k : ℝ} (hb : 0<β) (hb' : β≤1/2) (hK : 1≤K) (hA₀ : 0<A₀)
    (hA : 4*Dense.Revised.meanLossConstant*((m:ℝ)/M)^2≤A₀)
    (hSize : 16*(24*(m:ℝ)/M)^2*(m:ℝ)^2≤A₀^2*β^2*(2:ℝ)^M)
    (hCard : (Fintype.card (Dense.WordIndex M):ℝ)≤Real.exp (k*m))
    (hMass : (1/2:ℝ≥0∞)≤Dense.Revised.bookLaw m M (denseBookRetentionEvent m M T β b))
    {a : ℝ} (ha : 0<a) (hSep : ∀ j i, i≠j → a≤‖c i-c j‖^2)
    (hLabel : (Fintype.card I:ℝ)*Real.exp (-a/32)≤1/4)
    (hPayload : Real.exp (-(m:ℝ)/20)≤1/4)
    (hBlind : 4*Real.exp (-(Cloud.Revised.falseHitRate-k)*m)≤β/16)
    {Poff : ℝ≥0∞} (hBudget : (N:ℝ≥0∞)+Poff≤(Fintype.card I:ℝ≥0∞)/4) :
    let ψ := concreteLabeledSpatialGate
    let ζ := concreteLabeledTimeGate T
    let E := Dense.Revised.budget m A₀ β K
    let P := Measure.pi (fun _ : I =>
      retainedBookLaw (Dense.Revised.bookLaw m M) (denseBookRetentionEvent m M T β b))
    let σ := (Measure.pi (fun _ : Fin N => denseTrainingRowSeedLaw I r m M β)).prod offline
    let Bk := DenseBookArray I m M
    let H := Bk × (DenseLatentTraining I r m M N × Ω)
    let nativeScore := denseMaskedBorel Finset.univ c T β K E ψ ζ
    let score := fun books : Bk => fun q : PositiveQuery (r+m) =>
      Cloud.dilateField (Real.sqrt δ) (fixedGateDenseRawField c books T β K E) q.val.1 q.val.2
    let pred := fun p : H => actualDenseDataset c time p.2.1 p.1
    let physicalData := fun p : H => physicalDataset δ (pred p)
    let saved := fun p : H => A.result (score p.1) (physicalData p,p.2.2)
    let Q := fun p : H => fresh.map (fun l => F.result (score p.1) ((physicalData p,saved p),l))
    let count := fun p : H × Λ => F.queryCount (score p.1.1) ((physicalData p.1,saved p.1),p.2)
    let offCount := fun p : H => A.queryCount (score p.1) (physicalData p,p.2.2)
    let prior := fun p : H => ambientLabeledDensePrior c p.1 β
    let physicalPrior := fun p : H => Cloud.dilate (Real.sqrt δ) (prior p)
    let π := fun p : H => smoothed (physicalPrior p) δ
    let hPrior : ∀ p : H, IsProbabilityMeasure (prior p) := fun p =>
      ambientLabeledPrior_probability c (fun i => Dense.Revised.prior (p.1 i) β)
        (fun i => Dense.Revised.isProbabilityMeasure_prior hm hM _ hb.le (by linarith))
    let hπ : ∀ p : H, IsProbabilityMeasure (π p) := fun p => by
      let _ := hPrior p
      let _ : IsProbabilityMeasure (physicalPrior p) :=
        (Measure.isProbabilityMeasure_map_iff (physicalPosition_measurable (d:=r+m) (δ:=δ)).aemeasurable).2 inferInstance
      exact isProbabilityMeasure_smoothed _ _
    let hEq : ∀ books : Bk, score books=physicalReply δ (nativeScore books ∘ Subtype.val) hδ :=
      fun books => funext (fun q => physical_dense_labeled_score_exact_all_positive c books T β K E hδ q.property q.val.2)
    let hNative : ∀ books : Bk, Measurable (nativeScore books) := fun books => by
      have hm0 : Measurable (fun z : Bk × Query (r+m) => nativeScore z.1 z.2) :=
        denseMaskedBorel_joint hm hM _ c T hb.le hb' K E ψ ζ concreteLabeledSpatialGate_smooth.continuous.measurable
          (concreteLabeledTimeGate_smooth T).continuous.measurable
      exact hm0.comp (show Measurable (fun q : Query (r+m) => (books,q)) from measurable_const.prodMk measurable_id)
    let hScore : ∀ books : Bk, Measurable (score books) := fun books => by
      rw [hEq books]
      exact (measurable_const (a:=(Real.sqrt δ)⁻¹)).smul
        ((hNative books).comp (measurable_subtype_coe.comp (dilationQuery_measurable hδ)))
    let hQ : ∀ p : H, IsProbabilityMeasure (Q p) := fun p => by
      have hS : Measurable (fun l : Λ => ((physicalData p,saved p),l)) := measurable_const.prodMk measurable_id
      have hF : Measurable (fun l : Λ => F.result (score p.1) ((physicalData p,saved p),l)) :=
        (F.measurable_result' (hScore p.1)).comp hS
      exact (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
    let TV := fun p : H => @totalVariationDistance (Euc (r+m)) _ (π p) (Q p) (hπ p) (hQ p)
    let Hell := fun p : H => Real.sqrt
      (@squaredHellinger (Euc (r+m)) _ (π p) (Q p) (hπ p) (hQ p))
    let ν := P.prod σ
    (∫⁻ p, offCount p ∂ν)≤Poff →
    ((Integrable TV ν ∧ (∫ p, TV p ∂ν)≤β/8) ∨
      (Integrable Hell ν ∧ (∫ p, Hell p ∂ν)≤Real.sqrt (β/2)/4)) →
    ENNReal.ofReal (β*K/576) ≤ ∫⁻ p, count p ∂(ν.prod fresh) := by
  classical
  intro ψ ζ E P σ Bk H nativeScore score pred physicalData saved Q count offCount prior physicalPrior π
    hPrior hπ hEq hNative hScore hQ TV Hell ν hO hRisk
  let A₀N := normalizedOfflineProgram hδ A
  let F₀N := normalizedFreshProgram hδ F
  let nativeStored := fun p : H => A₀N.result (nativeScore p.1) (pred p,p.2.2)
  let nativeCount := fun p : H × Λ => F₀N.queryCount (nativeScore p.1.1) ((pred p.1,nativeStored p.1),p.2)
  let nativeOff := fun p : H => A₀N.queryCount (nativeScore p.1) (pred p,p.2.2)
  let nativeOut := fun p : H => fresh.map (fun l =>
    F₀N.result (nativeScore p.1) ((pred p,nativeStored p),l))
  have hCount (p : H × Λ) : nativeCount p=count p := by
    change F₀N.queryCount (nativeScore p.1.1) ((pred p.1,nativeStored p.1),p.2)=
      F.queryCount (score p.1.1) ((physicalData p.1,saved p.1),p.2)
    have H := (actual_two_phase_normalize_exact_all_counts hδ A F (nativeScore p.1.1)
      (pred p.1) p.1.2.2 p.2).2.2.1
    simpa only [A₀N,F₀N,nativeStored,physicalData,saved,hEq] using H
  have hOff (p : H) : nativeOff p=offCount p := by
    change A₀N.queryCount (nativeScore p.1) (pred p,p.2.2)=A.queryCount (score p.1) (physicalData p,p.2.2)
    have H (l : Λ) := (actual_two_phase_normalize_exact_all_counts hδ A F (nativeScore p.1)
      (pred p) p.2.2 l).2.1
    let _ : Nonempty Λ := nonempty_of_isProbabilityMeasure fresh
    simpa only [A₀N,physicalData,hEq] using H (Classical.choice ‹Nonempty Λ›)
  have hOutput (p : H) : nativeOut p=(Q p).map (nativePosition δ) := by
    have H := actual_normalized_conditional_output_is_dilated hδ A F fresh (nativeScore p.1)
      (hNative p.1) (pred p) p.2.2
    simpa only [nativeOut,A₀N,F₀N,nativeStored,Q,physicalData,saved,hEq] using H
  have hNativeOut (p : H) : IsProbabilityMeasure (nativeOut p) := by
    rw [hOutput p]
    let _ := hQ p
    exact (Measure.isProbabilityMeasure_map_iff nativePosition_measurable.aemeasurable).2 inferInstance
  let hNativeTarget (p : H) : IsProbabilityMeasure (smoothed (prior p) 1) :=
    @isProbabilityMeasure_smoothed (r+m) _ (hPrior p) _
  let nTV := fun p : H => @totalVariationDistance (Euc (r+m)) _
    (smoothed (prior p) 1) (nativeOut p) (hNativeTarget p) (hNativeOut p)
  let nHell := fun p : H => Real.sqrt (@squaredHellinger (Euc (r+m)) _
    (smoothed (prior p) 1) (nativeOut p) (hNativeTarget p) (hNativeOut p))
  have hMetric (p : H) : nTV p=TV p ∧ nHell p=Hell p := by
    let _ := hPrior p
    let _ := hQ p
    have H := physical_accuracy_eq_native_accuracy hδ (prior p) (Q p)
    simpa only [nTV,TV,nHell,Hell,hOutput p] using H
  have hTvEq : nTV=TV := funext (fun p => (hMetric p).1)
  have hHEq : nHell=Hell := funext (fun p => (hMetric p).2)
  have hCurrent : ((Integrable nTV ν ∧ (∫ p, nTV p ∂ν)≤β/8) ∨
      (Integrable nHell ν ∧ (∫ p, nHell p ∂ν)≤Real.sqrt (β/2)/4)) := by
    rwa [hTvEq,hHEq]
  have hOP : (∫⁻ p, nativeOff p ∂ν)≤Poff := by simpa only [hOff] using hO
  have hResult : ENNReal.ofReal (β*K/576) ≤ ∫⁻ p, nativeCount p ∂(ν.prod fresh) :=
    actual_labeled_moderate_conditional_fresh_lower A₀N F₀N offline fresh time c hm hM
      hb hb' hK hA₀ hA hSize hCard hMass ha hSep hLabel hPayload hBlind hBudget hOP hCurrent
  simpa only [hCount] using hResult

end
end DiffusionLower.Revision20261203
