import DiffusionLower.Revision20261203.PreprocessingLabeledCalibratedInput

/-! Absolute-calibrated moderate conditional fresh lower bound for the
original physical programs. The same relative-accuracy parameters
select the hard family, its recognized event mass, and its score budget. -/
open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3900000

open Dense.Revised (κ cloudCount A₀)
variable {Ω Λ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]
variable {r m N : ℕ}

theorem actual_labeled_calibrated_physical_conditional_fresh_lower
    (A : Algorithm ((Fin N → Euc (r+m)) × Ω) (PositiveQuery (r+m)) (Euc (r+m)) S)
    (F : Algorithm (((Fin N → Euc (r+m)) × S) × Λ) (PositiveQuery (r+m)) (Euc (r+m)) (Euc (r+m)))
    {δ u esc : ℝ} (hδ : 0<δ)
    (offline : Measure Ω) (fresh : Measure Λ)
    [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    (time : Fin N → ℝ)
    (HC : LabeledModerateFiniteBounds m r u esc)
    (hCloud : 8*log 2≤κ*(m:ℝ))
    (hK : 1≤calibratedModerateK m u esc)
    (c : CalibratedLabel m → Euc r) (hC : CalibratedLabeledCenterGeometry m r c)
    {Poff : ℝ≥0∞} (hBudget : (N:ℝ≥0∞)+Poff≤ENNReal.ofReal (exp (labeledAbsRate*(r+m:ℕ)))) :
    let β := labeledModerateMass u
    let K := calibratedModerateK m u esc
    let T := labeledAbsT
    let b := labeledAbsB
    let hm := HC.positiveM
    let hM := HC.positiveClouds
    let hb := HC.positiveMass
    let hb' := HC.massCap
    let ψ := concreteLabeledSpatialGate
    let ζ := concreteLabeledTimeGate T
    let E := Dense.Revised.budget m A₀ β K
    let P := Measure.pi (fun _ : (CalibratedLabel m) =>
      retainedBookLaw (Dense.Revised.bookLaw m (cloudCount κ m)) (denseBookRetentionEvent m (cloudCount κ m) T β b))
    let σ := (Measure.pi (fun _ : Fin N => denseTrainingRowSeedLaw (CalibratedLabel m) r m (cloudCount κ m) β)).prod offline
    let Bk := DenseBookArray (CalibratedLabel m) m (cloudCount κ m)
    let H := Bk × (DenseLatentTraining (CalibratedLabel m) r m (cloudCount κ m) N × Ω)
    let nativeScore : Bk → Query (r+m) → Euc (r+m) :=
      denseMaskedBorel Finset.univ c T β K E ψ ζ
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
    let targetLaw := fun p : H => smoothed (physicalPrior p) δ
    let hPrior : ∀ p : H, IsProbabilityMeasure (prior p) := fun p => by
      let _ : Nonempty (CalibratedLabel m) := Fin.pos_iff_nonempty.1 HC.positiveL
      exact ambientLabeledPrior_probability c (fun i => Dense.Revised.prior (p.1 i) β)
        (fun i => Dense.Revised.isProbabilityMeasure_prior hm hM _ hb.le (by linarith))
    let hπ : ∀ p : H, IsProbabilityMeasure (targetLaw p) := fun p => by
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
    let TV := fun p : H => @totalVariationDistance (Euc (r+m)) _ (targetLaw p) (Q p) (hπ p) (hQ p)
    let Hell := fun p : H => Real.sqrt
      (@squaredHellinger (Euc (r+m)) _ (targetLaw p) (Q p) (hπ p) (hQ p))
    let ν := P.prod σ
    (∫⁻ p, offCount p ∂ν)≤Poff →
    ((Integrable TV ν ∧ (∫ p, TV p ∂ν)≤u) ∨
      (Integrable Hell ν ∧ (∫ p, Hell p ∂ν)≤Real.sqrt u)) →
    ENNReal.ofReal ((m:ℝ)*esc^2/(147456*A₀*u)) ≤ ∫⁻ p, count p ∂(ν.prod fresh) := by
  classical
  intro β K T b hm hM hb hb' ψ ζ E P σ Bk H nativeScore score pred physicalData saved Q count
    offCount prior physicalPrior targetLaw hPrior hπ hEq hNative hScore hQ TV Hell ν hO hRisk
  let _ : Nonempty (CalibratedLabel m) := Fin.pos_iff_nonempty.1 HC.positiveL
  have hu : 0<u := by unfold labeledModerateMass at hb; linarith only [hb]
  have hBudget' : (N:ℝ≥0∞)+Poff≤(Fintype.card (CalibratedLabel m):ℝ≥0∞)/4 := by
    refine hBudget.trans ?_
    rw [Fintype.card_fin,← ENNReal.ofReal_natCast,← show ENNReal.ofReal (4:ℝ)=4 by norm_num,
      ← ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4)]
    exact ENNReal.ofReal_le_ofReal HC.paid
  have hTv : u≤β/8 := by unfold β labeledModerateMass; linarith only [hu]
  have hHell : sqrt u≤sqrt (β/2)/4 := by
    have hE : β/2=16*u := by unfold β labeledModerateMass; ring
    rw [hE,sqrt_mul (by norm_num : (0:ℝ)≤16),show sqrt (16:ℝ)=4 by norm_num]
    linarith
  have hRisk' : ((Integrable TV ν ∧ (∫ p, TV p ∂ν)≤β/8) ∨
      (Integrable Hell ν ∧ (∫ p, Hell p ∂ν)≤sqrt (β/2)/4)) :=
    hRisk.imp (fun h => ⟨h.1,h.2.trans hTv⟩) (fun h => ⟨h.1,h.2.trans hHell⟩)
  have hResult : ENNReal.ofReal (β*K/576) ≤ ∫⁻ p, count p ∂(ν.prod fresh) :=
    actual_labeled_moderate_physical_conditional_fresh_lower A F hδ offline fresh time c hm hM
      hb hb' hK Dense.Revised.A₀_pos (Dense.Revised.mean_budget_choice hCloud) HC.varianceSize HC.card
      HC.retained (by positivity [HC.positiveR] : (0:ℝ)<(r:ℝ)/4) hC.separation
      (by simpa only [Fintype.card_fin] using HC.label) HC.payload HC.blind hBudget' hO hRisk'
  exact (le_of_eq (congrArg ENNReal.ofReal (calibratedModerateK_rate_parameter (esc:=esc) (m:=m) hu).symm)).trans hResult

end
end DiffusionLower.Revision20261203
