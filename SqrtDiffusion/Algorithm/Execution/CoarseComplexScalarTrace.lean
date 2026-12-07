import SqrtDiffusion.Posterior.TrajectoryNeighborhood.CoarseHullScalarTrace
import SqrtDiffusion.Algorithm.Execution.CoarseComplexCorrection
import SqrtDiffusion.Parameters.CoarseInjectivityMargins
import SqrtDiffusion.Posterior.ChannelCovarianceTraceMoment
import SqrtDiffusion.Posterior.ExponentialMomentMean

/-! # The actual old row supplies the full-ellipse scalar trace budget

All intermediate absolute-moment guards are discharged from the original
calibration and accepted preceding prefix, before the current auxiliary tests.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory Set
open Predictor Posterior Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : H) (m : ℕ)
variable (hg : CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w))
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

/-- Unit mass and the dimension-free scalar trace are actual preceding-prefix conclusions. -/
theorem coarseTrajectory_prefix_complex_trace (hm : m≤J) (n : ℕ) (hn : n≤m)
    (q : Fin J) {u : ℂ}
    (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)) :
    (∫ y,coarseHullDensity prior J s h Cstar (z w)
      (coarsePriorCoefficient prior hJ s h (z w) n) q u y ∂Channel.posterior prior s (z w))=1 ∧
    ‖coarseHullScalarTrace prior J s h Cstar (z w)
      (coarsePriorCoefficient prior hJ s h (z w) n) q u‖≤38400*coarseTrajectoryDbar J b d1 h L Cstar := by
  have hT := coarseTrajectory_prefix_induction prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn
  exact coarseHullScalarTrace_norm_le prior J s h Cstar (z w) _ q (by omega)
    p.step_pos h3 hC hT p.tilt_guard p.epsilon_sq_guard
    (p.injectivity_own_start_budget (by linarith)) hu

/-- The genuine starting exponential moment gives the sharper starting trace budget. -/
theorem coarseTrajectory_prefix_start_trace (hm : m≤J) :
    0≤Channel.operatorTrace (Channel.posteriorCovariance prior s (z w)) ∧
    Channel.operatorTrace (Channel.posteriorCovariance prior s (z w))≤512*d1 := by
  have hT := coarseTrajectory_prefix_induction prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm 0 (by omega)
  have hs := posteriorCovariance_trace_nonneg_le_statistic prior s s (z w) (z w)
  simp only [sub_self,Real.exp_zero,one_pow,one_mul] at hs
  have he := hT.exp_start
  have hb := integrable_and_integral_le_of_exp_bound
    (measurable_channelExpMomentStatistic s (z w)) (channelExpMomentStatistic_nonneg s (z w))
    (by norm_num : (0:ℝ)<1/32) he.1 he.2
  refine ⟨hs.1,hs.2.trans ?_⟩
  convert hb.2 using 1
  ring

end SqrtDiffusion.Algorithm.Execution
