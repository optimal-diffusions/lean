import SqrtDiffusion.Algorithm.Execution.CoarseWeightedRadial
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.Execution.EulerNominalCertificates
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryTiltBudget
import SqrtDiffusion.ExpG.Parameters.CoarseWeightedRadialBudget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullAnalytic
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullConvergence
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullMoments
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullCovariance
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullMeanNorm
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget

/-! # Original accepted prefixes supply the weighted radial hypotheses and time costs -/
noncomputable section
open MeasureTheory InformationTheory
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Posterior
variable {ϑ : ℝ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {prior : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure prior]

theorem PositiveTrajectoryTested.weightedEulerHyp {s : ℝ} {z : EuclideanSpace ℝ ι}
    {u : κ → ℝ} {x : κ → EuclideanSpace ℝ ι} {L D Q δ : ℝ}
    (hT : PositiveTrajectoryTested ϑ prior s z u x L D Q δ) (σ : κ → ℂ)
    (hre : ∀ i, 0≤(σ i).re) (hsector : ∀ i, |(σ i).im|≤(σ i).re)
    (hcap : ∑ i, (σ i).re≤weightedEulerCap) :
    WeightedEulerHyp (Channel.posterior prior s z) (fun i => Channel.posterior prior (u i) (x i))
      σ (trajStat prior s z u x none) (channelExpMomentStatistic prior s z) ((2*ϑ/5))
      (positiveTrajectoryBudget L D Q δ) := by
  have hθpos : 0 < ϑ := hT.theta_pos
  have hθle : ϑ ≤ 1 / 32 := hT.theta_le
  have hi := integrable_channelComplexTilt_signal prior s z
  have hc := hT.common_exp
  refine
    { absolutelyContinuous := fun i => posterior_pair_absolutelyContinuous prior (u i) s (x i) z
      finiteKL := fun i => klDiv_posterior_pair_ne_top prior s (u i) z (x i)
      re_nonneg := hre
      sector := hsector
      mass := hcap
      measurable_S := measurable_trajStat prior s z u x none
      integrable_S := hi.const_inner (z-Channel.posteriorMean prior s z)
      centered_S := ?_
      measurable_Θ := measurable_channelExpMomentStatistic s z
      nonneg_Θ := channelExpMomentStatistic_nonneg s z
      bound_S := ?_
      theta_pos := by positivity
      one_le_D := hT.one_le_budget
      exp_integrable_base := hc.1.1
      exp_bound_base := hc.1.2
      exp_integrable_tested := fun i => (hc.2 i).1
      exp_bound_tested := fun i => (hc.2 i).2 }
  · change (∫ y, ⟪z-Channel.posteriorMean prior s z,Channel.posteriorFluctuation prior s z y⟫
      ∂Channel.posterior prior s z)=0
    rw [integral_inner hi,Channel.integral_posteriorFluctuation,inner_zero_right]
  · intro y
    exact le_add_of_nonneg_left (sq_nonneg _)

end SqrtDiffusion.RhoJ.ExpG
namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Algorithm.Execution
variable {ϑ : ℝ}
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : H) (m : ℕ)
variable (hg : CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w))
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

end SqrtDiffusion.RhoJ.ExpG

