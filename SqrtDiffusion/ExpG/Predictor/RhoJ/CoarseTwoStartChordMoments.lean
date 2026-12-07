import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartChordMoments
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.Execution.CoarseTwoStartOffsetControl
import SqrtDiffusion.ExpG.Algorithm.Execution.EulerNominalCertificates
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryTiltBudget
import SqrtDiffusion.ExpG.Parameters.CoarseTwoStartCovarianceBudget
import SqrtDiffusion.ExpG.Parameters.CoarseTwoStartOffsetBudget
import SqrtDiffusion.ExpG.Posterior.ConvexResidualMoment
import SqrtDiffusion.ExpG.Posterior.HellingerCommonCentre
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullAnalytic
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullConvergence
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullMoments
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullCovariance
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullMeanNorm
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseAuxiliaryCollision
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseAuxiliarySegment
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseFrobeniusCovariance
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullBounds
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullDomain
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullLikelihoodBound
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullMoment
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseInjectivitySuppliers
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryBase
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryClosure
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryCoefficients
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryHellinger
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryInduction
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryRows
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryStep
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartChord
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartCommonCentre
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartComparison
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartCovariance
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartCovarianceCore
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartCrossDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartHull
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartMomentInputs
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartOffsetControl
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartOffsetData
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartOffsetStartup
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartResidualMoment
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartSecondMoment
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartVertexCertificates
import SqrtDiffusion.ExpG.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # Actual spatial-chord weighted exponential moments -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.RhoJ
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable [RhoJOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : Bool → EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : ∀ i, RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 (z i) m)
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m) (a : HullIndex J)
variable (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1)
variable (hcollision : coarseAuxiliarySegment cρ prior hJ s h Cstar (k0,a) θ (z false)=
  coarseAuxiliarySegment cρ prior hJ s h Cstar (k0,a) θ (z true))
include hg p h3 hC heps hepsL hm hk0 hθ hcollision


variable (n : ℕ) (hn : n≤m) (q : Fin J) (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1)
variable (u : ℂ)
include hn hlam

/-- A positive weighted neighborhood is supplied for the actual density, with the literal
Euler offset still present and without any new moment hypothesis. -/
theorem coarseTwoStart_chord_weighted_exp_moment
    (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) (hp : MemLp id 2 prior) :
    Integrable (fun y => ‖channelComplexTiltDensity prior s (z false)
      (coarseTwoStartChordParameter prior hJ s h z n q lam u) y‖ *
        Real.exp (((ϑ/10))*coarseTwoStartStatistic prior s z lam y))
      (Channel.posterior prior s (z false)) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hc := (coarseTwoStart_offset_norm_guards p
    (coarseTwoStart_offset_scalar_bound cρ hJ s h Cstar p.step_pos h3 hC q hu)).1
  have hEta : ((ϑ/10):ℝ)+‖hullEulerOffset s h u‖≤(ϑ/5) := by
    nlinarith [p.two_start_offset_budget_one,norm_nonneg (hullEulerOffset s h u)]
  have hi := (coarseTwoStart_offset_exp_moment cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu hp hEta).1
  have hid := coarseTwoStart_chord_identification cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu hp
  exact hi.congr (hid.density_eq.mono fun y hy => by dsimp only; rw [hy])

include q in
/-- Startup has its own weighted neighborhood, independent of all panel membership. -/
theorem coarseTwoStart_chord_startup_weighted_exp_moment (hp : MemLp id 2 prior) :
    Integrable (fun y => ‖channelComplexTiltDensity prior s (z false)
      (channelComplexRealParameter 0 (lam • (z true-z false))) y‖ *
        Real.exp (((ϑ/5))*coarseTwoStartStatistic prior s z lam y))
      (Channel.posterior prior s (z false)) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hi := (coarseTwoStart_offset_startup_exp_moment cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam hp).1
  have hid := coarseTwoStart_chord_startup_identification cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam
  exact hi.congr (hid.density_eq.mono fun y hy => by dsimp only; rw [hy])

end SqrtDiffusion.RhoJ.ExpG

