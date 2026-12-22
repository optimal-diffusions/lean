import DiffusionLower.Revision20261203.PreprocessingOriginalPaddingPrograms

/-! The retained low-dimensional experiment has the actual projected
terminal law. Full-run output is projected, so conditional TV cannot
increase, for every fixed observed data and complete saved history. -/
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2100000

variable {m p d N : ℕ} {esc : ℝ} {Ω Λ S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

def OriginalPaddableUnitInput.conditionalOutputKernel (I : OriginalPaddableUnitInput m d esc)
    (A : OriginalPrep m N Ω S) (F : OriginalFresh m N S Λ)
    (fresh : Measure Λ) [IsProbabilityMeasure fresh] : Kernel (PairData m N × Ω) (Euc m) :=
  ambientConditionalOutputKernel A F fresh I.field I.field_ok.measurable

instance OriginalPaddableUnitInput.conditionalOutputKernel_markov (I : OriginalPaddableUnitInput m d esc)
    (A : OriginalPrep m N Ω S) (F : OriginalFresh m N S Λ)
    (fresh : Measure Λ) [IsProbabilityMeasure fresh] :
    IsMarkovKernel (I.conditionalOutputKernel A F fresh) :=
  ambientConditionalOutputKernel_markov A F fresh I.field I.field_ok.measurable

def OriginalPaddableUnitInput.conditionalTV (I : OriginalPaddableUnitInput m d esc)
    (A : OriginalPrep m N Ω S) (F : OriginalFresh m N S Λ)
    (fresh : Measure Λ) [IsProbabilityMeasure fresh] (u : PairData m N × Ω) : ℝ :=
  let _ : IsProbabilityMeasure (smoothed I.prior 1) := isProbabilityMeasure_smoothed _ _
  totalVariationDistance (smoothed I.prior 1) (I.conditionalOutputKernel A F fresh u)

theorem OriginalPaddableUnitInput.conditionalTV_integrable (I : OriginalPaddableUnitInput m d esc)
    (A : OriginalPrep m N Ω S) (F : OriginalFresh m N S Λ)
    (fresh : Measure Λ) [IsProbabilityMeasure fresh] (ν : Measure (PairData m N × Ω))
    [IsFiniteMeasure ν] :
    Integrable (I.conditionalTV A F fresh) ν := by
  let _ : IsProbabilityMeasure (smoothed I.prior 1) := isProbabilityMeasure_smoothed _ _
  exact integrable_conditional_TV_kernel ν (Kernel.const _ (smoothed I.prior 1)) (I.conditionalOutputKernel A F fresh)

theorem originalPadConditionalOutput_eq (hm : 0<m) (I : OriginalPaddableUnitInput m (m+p) esc)
    (A : OriginalPrep (m+p) N Ω S) (F : OriginalFresh (m+p) N S Λ)
    (fresh : Measure Λ) [IsProbabilityMeasure fresh] (x : PairData m N × (PairData p N × Ω)) :
    let y := originalPadPrepObserve x
    let J := originalPadUnitInput hm I
    I.conditionalOutputKernel (originalPadNativePrep A) (originalPadNativeFresh F) fresh x =
      (ambientConditionalOutputKernel A F fresh J.field J.field_ok.measurable y).map
        (Dense.projection (originalPadDim m p)) := by
  intro y J
  let f := J.positiveOracle
  let g : Λ → Euc (m+p) := fun l => F.result f ((y.1,A.result f y),l)
  have hf : Measurable f := J.field_ok.measurable.comp measurable_subtype_coe
  have hg : Measurable g := (F.measurable_result' hf).comp (measurable_const.prodMk measurable_id)
  change fresh.map _=(fresh.map g).map _
  rw [Measure.map_map (Dense.projection (originalPadDim m p)).measurable hg]
  congr 1
  funext l
  exact (originalPad_counts_and_output hm I A F x l).2.2.2

theorem originalPadConditionalTV_le (hm : 0<m) (I : OriginalPaddableUnitInput m (m+p) esc)
    (A : OriginalPrep (m+p) N Ω S) (F : OriginalFresh (m+p) N S Λ)
    (fresh : Measure Λ) [IsProbabilityMeasure fresh] (x : PairData m N × (PairData p N × Ω)) :
    I.conditionalTV (originalPadNativePrep A) (originalPadNativeFresh F) fresh x≤
      ambientConditionalLoss false A F fresh (originalPadUnitInput hm I) (originalPadPrepObserve x) := by
  let y := originalPadPrepObserve x
  let J := originalPadUnitInput hm I
  let P := J.target
  let Q := ambientConditionalOutputKernel A F fresh J.field J.field_ok.measurable
  let _ : IsMarkovKernel Q := ambientConditionalOutputKernel_markov A F fresh J.field J.field_ok.measurable
  let f := Dense.projection (originalPadDim m p)
  let R := I.conditionalOutputKernel (originalPadNativePrep A) (originalPadNativeFresh F) fresh
  have hT : P.map f=smoothed I.prior 1 := originalPad_target_projection hm I
  have hQ : R x=(Q y).map f := originalPadConditionalOutput_eq hm I A F fresh x
  have hComparison := totalVariationDistance_map_le P (Q y) f f.measurable
  have custom (P' Q' T' R' : Measure (Euc m)) [IsProbabilityMeasure P'] [IsProbabilityMeasure Q']
      [IsProbabilityMeasure T'] [IsProbabilityMeasure R'] (hP : P'=T') (hR : Q'=R') :
      totalVariationDistance P' Q'=totalVariationDistance T' R' := by
    subst T'; subst R'
    rfl
  let _ : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff f.measurable.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure ((Q y).map f) :=
    (Measure.isProbabilityMeasure_map_iff f.measurable.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure (smoothed I.prior 1) := isProbabilityMeasure_smoothed _ _
  change totalVariationDistance (smoothed I.prior 1) (R x)≤totalVariationDistance P (Q y)
  exact (custom _ _ _ _ hT.symm hQ).le.trans hComparison

end
end DiffusionLower.Revision20261203
