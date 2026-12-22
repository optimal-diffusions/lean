import SqrtDiffusion.CurrentUpper.Count.LocalScoreEnergy
import SqrtDiffusion.CurrentUpper.SourceQueryKernelKL

/-! The same actual source auxiliary kernel uses the conditional row score that the raw history sums. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper.SourceQueryProblem
open MeasureTheory ProbabilityTheory InformationTheory
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.NovemberGridPadding.SinglePath SqrtDiffusion.Algorithm.V3Sampler
open scoped ENNReal
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceQueryProblem S d prior)

theorem exactScoreEnergy_eq_rowScore (b : ℝ) (hb : P.s+P.h≤b) (l : P.KernelLabels) :
    P.exactScoreEnergy l=rowScore (panelTrAll prior P.hDprior P.moment P.heta.le b)
      (posteriorScoreError prior (SqrtDiffusion.Oracle.normalizedField P.score)) P.s (P.s+P.h) l.1 := by
  unfold exactScoreEnergy
  rw [localExactState_law]
  exact Count.local_exact_score_energy_eq_rowScore prior P.hDprior P.moment P.heta.le P.hh.le hb
    (SqrtDiffusion.Oracle.normalizedField P.score) (SqrtDiffusion.Oracle.measurable_normalizedField P.score_measurable) l.1

theorem auxiliaryKernel_KL_rowScore (b : ℝ) (hb : P.s+P.h≤b)
    (K : Kernel P.KernelLabels (EuclideanSpace ℝ (Fin d))) (hK : P.IdentifiesAuxiliary K) (l : P.KernelLabels) :
    klDiv (reverseTransitionKernel (a:=P.s) (b:=P.s+P.h) prior P.hDprior P.moment P.heta.le
      (le_add_of_nonneg_right P.hh.le) l.1) (K l)≤ENNReal.ofReal (1/P.eta)*
      rowScore (panelTrAll prior P.hDprior P.moment P.heta.le b)
        (posteriorScoreError prior (SqrtDiffusion.Oracle.normalizedField P.score)) P.s (P.s+P.h) l.1 := by
  have hh:=P.auxiliaryKernel_KL K hK l
  rw [P.exactScoreEnergy_eq_rowScore b hb l] at hh
  exact hh

end SqrtDiffusion.CurrentUpper.SourceQueryProblem
