import SqrtDiffusion.CurrentMatching.PreprocessingCleanLaw
import SqrtDiffusion.CurrentMatching.WindowCombinedLedger

/-! Public clean-batch loss and total count transported to the actual
combined positive-time execution, before any hard instance is chosen. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.Preprocessing
open KernelCompiler DiffusionLower DiffusionLower.Revision20261203
open WindowPreprocessing
variable {d N : ℕ} {T : PublicTwoStage d N}

theorem public_first_count (A : Realization T) {δ esc : ℝ} (I : Input d d δ esc) :
    (firstProgram (prepProgram A) (freshProgram A)).expectedCount I.positiveOracle
      ((trainingLaw N I.prior).prod (tapeLaw.prod tapeLaw))=(N:ℝ≥0∞)+publicFreshCount T I := by
  rw [firstProgram_expected_count _ _ _ _ _ _ I.measurable_positiveOracle
    (fun p => (prepProgram_exact_count A I.positiveOracle p).2)]
  exact congrArg (fun q => (N:ℝ≥0∞)+q) (fresh_count_law A I)

theorem public_first_terminates (A : Realization T) {δ esc : ℝ} (I : Input d d δ esc)
    (hTerm : publicTerminates T I) :
    ∀ᵐ p ∂(trainingLaw N I.prior).prod (tapeLaw.prod tapeLaw),
      (firstProgram (prepProgram A) (freshProgram A)).Halts I.positiveOracle p := by
  apply firstProgram_halts_ae _ _ _ _ _ _ I.measurable_positiveOracle
    (fun p => (prepProgram_exact_count A I.positiveOracle p).1)
  exact (fresh_termination_law A I).1 hTerm

theorem public_first_clean_law (A : Realization T) {δ esc : ℝ} (I : Input d d δ esc)
    (hTerm : publicTerminates T I) :
    (fun D => programCleanKernel (firstProgram (prepProgram A) (freshProgram A))
      (tapeLaw.prod tapeLaw) I.positiveOracle D)=ᵐ[trainingLaw N I.prior] publicCleanKernel T I := by
  have hF := (fresh_termination_law A I).1 hTerm
  have hOne := firstProgram_conditional_law_ae (prepProgram A) (freshProgram A)
    (trainingLaw N I.prior) tapeLaw tapeLaw I.positiveOracle I.measurable_positiveOracle
    (fun p => (prepProgram_exact_count A I.positiveOracle p).1) hF
  filter_upwards [hOne,clean_conditional_law_ae A I hTerm] with D hD hC
  rw [programCleanKernel_apply _ _ _ I.measurable_positiveOracle D]
  exact hD.trans hC

private theorem first_metric_congr (P Q R : Measure (Euc d))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R] (h : Q=R) :
    totalVariationDistance P Q=totalVariationDistance P R := by
  subst R
  rfl

theorem public_first_clean_loss (A : Realization T) {esc : ℝ} (I : Input d d 1 esc)
    (hTerm : publicTerminates T I) :
    programCleanLoss (firstProgram (prepProgram A) (freshProgram A)) (tapeLaw.prod tapeLaw) I=
      publicCleanLoss false T I := by
  let _ := programCleanKernel_markov (firstProgram (prepProgram A) (freshProgram A))
    (tapeLaw.prod tapeLaw) I.positiveOracle I.measurable_positiveOracle
  apply integral_congr_ae
  filter_upwards [public_first_clean_law A I hTerm] with D hD
  exact first_metric_congr I.target _ _ hD

end SqrtDiffusion.CurrentMatching.Preprocessing
