import SqrtDiffusion.CurrentMatching.PreprocessingFirstLaw
import SqrtDiffusion.CurrentMatching.WindowCombinedLedger

/-! The clean-only loss of a combined run equals the original two-stage loss. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
namespace SqrtDiffusion.CurrentMatching.Preprocessing
open DiffusionLower DiffusionLower.Revision20261203 WindowPreprocessing
variable {d N : ℕ} {Ω Λ Z : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace Z]

private theorem first_loss_congr (P Q R : Measure (Euc d))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R] (h : Q=R) :
    totalVariationDistance P Q=totalVariationDistance P R := by subst R; rfl

theorem firstProgram_clean_loss (A : OriginalPrep d N Ω Z) (F : OriginalFresh d N Z Λ)
    (offline : Measure Ω) (fresh : Measure Λ) [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    {esc : ℝ} (I : Input d d 1 esc) (hA : ∀ p, A.Halts I.positiveOracle p)
    (hF : ∀ᵐ p ∂((trainingLaw N I.prior).prod offline).prod fresh,
      F.Halts I.positiveOracle ((p.1.1,A.result I.positiveOracle p.1),p.2)) :
    programCleanLoss (firstProgram A F) (offline.prod fresh) I=
      ∫ D, originalDataOnlyLoss false A F offline fresh I D ∂trainingLaw N I.prior := by
  let _ := programCleanKernel_markov (firstProgram A F) (offline.prod fresh)
    I.positiveOracle I.measurable_positiveOracle
  let _ := originalDataOnlyOutputKernel_markov A F offline fresh I.positiveOracle I.measurable_positiveOracle
  apply integral_congr_ae
  filter_upwards [firstProgram_conditional_law_ae A F (trainingLaw N I.prior) offline fresh
    I.positiveOracle I.measurable_positiveOracle hA hF] with D hD
  rw [← programCleanKernel_apply (firstProgram A F) (offline.prod fresh) I.positiveOracle I.measurable_positiveOracle D] at hD
  exact first_loss_congr I.target _ _ hD

end SqrtDiffusion.CurrentMatching.Preprocessing
