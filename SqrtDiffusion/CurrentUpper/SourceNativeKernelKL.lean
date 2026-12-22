import SqrtDiffusion.CurrentUpper.SourceKernelFamily
import SqrtDiffusion.CurrentUpper.SourcePhysicalHistoryLaw
import SqrtDiffusion.CurrentUpper.Count.QueryScoreEnergy

/-! At every allowed native address the same fixed auxiliary kernel has
exact conditional endpoint KL bounded by the row score used in the history. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
namespace SqrtDiffusion.CurrentUpper.SourceSiteProblem
open MeasureTheory ProbabilityTheory InformationTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.Algorithm.V3Sampler SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceSiteProblem S d prior)
local notation "X" => EuclideanSpace ℝ (Fin d)

theorem nativeExactRows_atLength (j : Level (P.parameters.scaleCount d))
    (hj : Allowed (P.parameters.gridCount d) (P.parameters.scaleCount d) P.site.val j.val) (z : X) :
    P.nativeExactRows (P.site,j) z=
      reverseTransitionKernel (a:=P.time) (b:=P.time+P.config.stepAt (P.parameters.gridCount d) j)
        prior P.hDprior P.moment P.heta.le
        (le_add_of_nonneg_right (P.config.stepAt_pos P.gridSetup.time P.gridSetup.count j).le) z:=by
  have he : gridPhysicalStep (N:=P.parameters.gridCount d) P.config.a P.config.b j=
      P.config.stepAt (P.parameters.gridCount d) j:=rfl
  have H:=analyticPanel_pairRows_admissible prior P.hDprior P.moment P.heta.le
    P.comparisonTime.le P.gridSetup.count P.site j hj.2 z
  simpa only [nativeExactRows,he] using H

set_option maxHeartbeats 800000 in
theorem native_auxiliaryKernel_KL (F : SourceKernelFamily P) (j : Level (P.parameters.scaleCount d))
    (hj : Allowed (P.parameters.gridCount d) (P.parameters.scaleCount d) P.site.val j.val)
    (l : SourceFiniteLabels d (P.config.Jp*P.config.m)) :
    klDiv (P.nativeExactRows (P.site,j) l.1) (F.auxiliary (P.site,j) l)≤ENNReal.ofReal (1/P.eta)*
      rowScore (panelTrAll prior P.hDprior P.moment P.heta.le P.config.b)
        (posteriorScoreError prior (SqrtDiffusion.Oracle.normalizedField P.score))
        P.time (P.time+P.config.stepAt (P.parameters.gridCount d) j) l.1:=by
  let Q:=P.atLength j hj
  have hIdent:=P.native_identifies_query F.meshPositive F.meshDegree j hj (F.auxiliary (P.site,j))
    (F.identifies P.site P.live j)
  have H:=Q.auxiliaryKernel_KL_rowScore P.config.b (source_grid_length_end P.config P.comparisonTime P.gridSetup.count P.site j hj.2) (F.auxiliary (P.site,j)) hIdent l
  rw [P.nativeExactRows_atLength j hj l.1]
  exact H

end SqrtDiffusion.CurrentUpper.SourceSiteProblem
