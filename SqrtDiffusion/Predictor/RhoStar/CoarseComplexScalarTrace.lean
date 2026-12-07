import SqrtDiffusion.Predictor.RhoStar.CoarseHullScalarTrace
import SqrtDiffusion.Predictor.RhoStar.CoarseComplexCorrection
import SqrtDiffusion.Parameters.CoarseInjectivityMargins
import SqrtDiffusion.Posterior.ChannelCovarianceTraceMoment
import SqrtDiffusion.Posterior.ExponentialMomentMean
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoStar.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryInduction
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryStep
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryBase
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryPrefix
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryDisplacement
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.Predictor.RhoStar.CoarseHullReal
import SqrtDiffusion.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.Predictor.RhoStar.PanelLocalAnalyticIntegral
import SqrtDiffusion.Predictor.RhoStar.ComplexTimeDenominator
import SqrtDiffusion.Predictor.RhoStar.CoarseHullAbsoluteMoments
import SqrtDiffusion.Predictor.RhoStar.CoarseHullLikelihoodBound
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDensity
import SqrtDiffusion.Algorithm.Execution.CoarseComplexScalarTrace
import SqrtDiffusion.Predictor.RhoStar.Basic
import SqrtDiffusion.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # The actual old row supplies the full-ellipse scalar trace budget

All intermediate absolute-moment guards are discharged from the original
calibration and accepted preceding prefix, before the current auxiliary tests.
-/
noncomputable section
namespace SqrtDiffusion.RhoStar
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
variable (hg : RhoGood cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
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
      (coarsePriorCoefficient prior hJ s h z n) q u‖≤38400*coarseTrajectoryDbar J b d1 h L Cstar := by
  have hT := coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm n hn
  exact coarseHullScalarTrace_norm_le cρ prior J s h Cstar z _ q (by omega)
    p.step_pos h3 hC hT p.tilt_guard p.epsilon_sq_guard
    (p.injectivity_own_start_budget (by linarith)) hu

/-- The genuine starting exponential moment gives the sharper starting trace budget. -/
theorem coarseTrajectory_prefix_start_trace (hm : m≤J) :
    0≤Channel.operatorTrace (Channel.posteriorCovariance prior s z) ∧
    Channel.operatorTrace (Channel.posteriorCovariance prior s z)≤512*d1 := by
  have hT := coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm 0 (by omega)
  have hs := posteriorCovariance_trace_nonneg_le_statistic prior s s z z
  simp only [sub_self,Real.exp_zero,one_pow,one_mul] at hs
  have he := hT.exp_start
  have hb := integrable_and_integral_le_of_exp_bound
    (measurable_channelExpMomentStatistic s z) (channelExpMomentStatistic_nonneg s z)
    (by norm_num : (0:ℝ)<1/32) he.1 he.2
  refine ⟨hs.1,hs.2.trans ?_⟩
  convert hb.2 using 1
  ring

end SqrtDiffusion.RhoStar
