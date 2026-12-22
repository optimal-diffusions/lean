import DiffusionLower.CurrentManuscript.PreprocessingTailShortSpan
import DiffusionLower.CurrentManuscript.DenseAllRange
import SqrtDiffusion.CurrentMatching.PreprocessingRescaling

/-! The tiny-accuracy batch obstruction preserves the actual physical conditional loss. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace DiffusionLower.CurrentManuscript
open Revision20261203 SqrtDiffusion.CurrentMatching.Preprocessing

theorem current_tail_batch_short_span_physical {d N : ℕ} (hd : 1≤d) {δ J esc ε C : ℝ}
    (hδ : 0<δ) (hδ1 : δ≤1) (hC : 258≤C)
    (hJ : 128≤J) (hJd : J≤d) (hε : 0<ε) (hε' : ε≤Real.exp (-4*J))
    (hN : (N:ℝ)≤Real.exp J)
    {Ω Λ T : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace T]
    (A : OriginalPrep d N Ω T) (F : OriginalFresh d N T Λ)
    (offline : Measure Ω) (fresh : Measure Λ) [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    (S : Set (Input d d δ esc)) (hClass : allTimeBothScoresClass d d δ esc C ⊆ S)
    (hAcc : ∀ I∈S, (∫ x, ambientConditionalLoss true A F fresh I x
      ∂originalTrainingLaw (N:=N) .clean δ I.prior offline)≤ε) :
    esc^2*J≤327680*ε^2 := by
  apply current_tail_batch_short_span hd hJ hJd hε hε' hN
    (unitNormalizePrep hδ A) (unitNormalizeFresh hδ F) .clean offline fresh
  intro I hI
  have hmem := hClass (allTimeBothScoresClass_mono hδ.le hC (unitDilationInput_allTimeBoth hd hδ hδ1 I hI))
  rw [unitNormalize_conditional_loss_integral hd hδ hδ1 A F offline fresh I true]
  exact hAcc _ hmem

end DiffusionLower.CurrentManuscript
