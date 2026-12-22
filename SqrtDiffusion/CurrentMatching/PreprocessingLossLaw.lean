import SqrtDiffusion.CurrentMatching.PreprocessingTermination

/-! Conditional TV and ordinary Hellinger are compared before averaging
against the exact public dataset law. No marginal-output loss is substituted. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.Preprocessing
open KernelCompiler DiffusionLower DiffusionLower.Revision20261203
variable {d N : ℕ} {T : PublicTwoStage d N}

def conditionalLossAt (useH : Bool) (T : PublicTwoStage d N) {D δ esc : ℝ}
    (I : Input d D δ esc) (data : Dataset d N) : ℝ :=
  if useH then Real.sqrt (squaredHellinger I.target (conditionalVersion T I data))
    else totalVariationDistance I.target (conditionalVersion T I data)

theorem measurable_conditionalLossAt (useH : Bool) (T : PublicTwoStage d N)
    {D δ esc : ℝ} (I : Input d D δ esc) : Measurable (conditionalLossAt useH T I) := by
  let P : Kernel (Dataset d N) (Euc d) := Kernel.const _ I.target
  cases useH
  · exact measurable_conditional_TV_kernel P (conditionalVersion T I)
  · exact (measurable_squaredHellinger_kernel P (conditionalVersion T I)).sqrt

theorem conditional_loss_law (useH : Bool) (A : Realization T) {δ esc : ℝ}
    (I : Input d d δ esc) (ht : publicTerminates T I) :
    (∫ p, ambientConditionalLoss useH (prepProgram A) (freshProgram A) tapeLaw I p
      ∂originalTrainingLaw (N:=N) .clean δ I.prior tapeLaw) = publicConditionalLoss useH T I := by
  have hdata := measurable_observedDataset A I.positiveOracle I.measurable_positiveOracle
  have hloss := measurable_conditionalLossAt useH T I
  unfold publicConditionalLoss
  change _ = ∫ data, conditionalLossAt useH T I data ∂publicDatasetLaw T I
  rw [← observedDataset_originalTrainingLaw A I,integral_map hdata.aemeasurable hloss.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [fresh_conditional_law_ae A I ht] with p hp
  have hp' : ambientConditionalOutputKernel (prepProgram A) (freshProgram A) tapeLaw
      I.field I.field_ok.measurable p = conditionalVersion T I (observedDataset A I.positiveOracle p) := hp
  simp only [ambientConditionalLoss,conditionalLossAt,hp']


end SqrtDiffusion.CurrentMatching.Preprocessing
