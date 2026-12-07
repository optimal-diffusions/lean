import SqrtDiffusion.Algorithm.Execution.ScoreProgram
import SqrtDiffusion.Corrector.NovemberLearnedClippedComparison

/-! The single physical score instruction of the revised clipped corrector.
The time-dependent guide force is subtracted *after* scaling the normalized
learned mean, exactly as in the new version of the paper. -/

open MeasureTheory Set SqrtDiffusion.Algorithm.Execution ScoreProgram
noncomputable section
namespace SqrtDiffusion.Corrector.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Physical time is `s+u`; normalization of the score oracle is performed
by `normalizedAsk` rather than silently replacing it by a posterior-mean oracle. -/
def physicalLearnedResidualProgram (s η R : ℝ) (force : ℝ → E) (u : ℝ) (y : E) :
    ScoreProgram ι E :=
  (normalizedAsk (⟨s+u,y⟩ : Oracle.ScoreEvaluation (ι := ι))).map
    (fun a => radialClip R ((1+η) • a-force u))

theorem physicalLearnedResidualProgram_exactCalls (s η R : ℝ) (force : ℝ → E) (u : ℝ) (y : E) :
    ExactCalls 1 (physicalLearnedResidualProgram s η R force u y) :=
  (normalizedAsk_exactCalls _).map _

theorem physicalLearnedResidualProgram_run (s η R : ℝ) (force : ℝ → E)
    (score : ℝ → E → E) (u : ℝ) (y : E) :
    (run score (physicalLearnedResidualProgram s η R force u y)).1 =
      clipField R (scoreResidual η force (fun v x => Oracle.normalizedField score (s+v) x)) u y := rfl

theorem physicalLearnedResidualProgram_measurable (s η R : ℝ) (force : ℝ → E)
    (hf : Measurable force) (score : ℝ → E → E) (hm : Measurable (Function.uncurry score)) :
    Measurable (fun p : ℝ × E => (run score (physicalLearnedResidualProgram s η R force p.1 p.2)).1) :=
  measurable_radialClip measurable_const
    ((((Oracle.measurable_normalizedField hm).comp
      ((measurable_const.add measurable_fst).prodMk measurable_snd)).const_smul (1+η)).sub
      (hf.comp measurable_fst))

theorem physicalLearnedResidualProgram_bound (s η : ℝ) {R : ℝ} (hR : 0 ≤ R) (force : ℝ → E)
    (score : ℝ → E → E) (u : ℝ) (y : E) :
    ‖(run score (physicalLearnedResidualProgram s η R force u y)).1‖ ≤ R := norm_radialClip_le hR _

end SqrtDiffusion.Corrector.November
