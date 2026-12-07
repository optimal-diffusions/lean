import SqrtDiffusion.Predictor.RhoStar.CoarseComplexScalarTrace
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.Execution.EulerNominalCertificates
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryTiltBudget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullAnalytic
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullConvergence
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullMoments
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullCovariance
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullMeanNorm
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseComplexCorrection
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullAbsoluteMoments
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullLikelihoodBound
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullScalarTrace
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryBase
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryInduction
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryStep
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # The actual old row supplies the full-ellipse scalar trace budget

All intermediate absolute-moment guards are discharged from the original
calibration and accepted preceding prefix, before the current auxiliary tests.
-/
noncomputable section
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (CoarseTrajectoryScale)
open SqrtDiffusion.RhoStar
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open MeasureTheory Set
open Predictor Posterior Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

/-- Unit mass and the dimension-free scalar trace are actual preceding-prefix conclusions. -/
theorem coarseTrajectory_prefix_complex_trace (hm : m≤J) (n : ℕ) (hn : n≤m)
    (q : Fin J) {u : ℂ}
    (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) :
    (∫ y,coarseHullDensity cρ prior J s h Cstar z
      (coarsePriorCoefficient prior hJ s h z n) q u y ∂Channel.posterior prior s z)=1 ∧
    ‖coarseHullScalarTrace cρ prior J s h Cstar z
      (coarsePriorCoefficient prior hJ s h z n) q u‖≤1200/ϑ*coarseTrajectoryDbar J b d1 h L Cstar := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hT := coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm n hn
  exact coarseHullScalarTrace_norm_le cρ prior J s h Cstar z _ q (by omega)
    p.step_pos h3 hC hT p.tilt_guard p.epsilon_sq_guard
    (p.injectivity_own_start_budget (by linarith)) hu

/-- The genuine starting exponential moment gives the sharper starting trace budget. -/
theorem coarseTrajectory_prefix_start_trace (hm : m≤J) :
    0≤Channel.operatorTrace (Channel.posteriorCovariance prior s z) ∧
    Channel.operatorTrace (Channel.posteriorCovariance prior s z)≤16*d1/ϑ := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hT := coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm 0 (by omega)
  have hs := posteriorCovariance_trace_nonneg_le_statistic prior s s z z
  simp only [sub_self,Real.exp_zero,one_pow,one_mul] at hs
  have he := hT.exp_start
  have hb := integrable_and_integral_le_of_exp_bound
    (measurable_channelExpMomentStatistic s z) (channelExpMomentStatistic_nonneg s z)
    (by positivity : (0:ℝ)<ϑ) he.1 he.2
  refine ⟨hs.1,hs.2.trans ?_⟩
  convert hb.2 using 1

end SqrtDiffusion.RhoStar.ExpG

