import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartSecantReal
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
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartChordDerivative
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartChordMoments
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
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartSecant
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartSecondMoment
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartVertexCertificates
import SqrtDiffusion.ExpG.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # Existing posterior means on real panels and separate startup -/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.RhoJ
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor Parameters
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable [RhoJOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

variable {H : Type*}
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
variable (n : ℕ) (hn : n≤m) (q : Fin J)
include hg p h3 hC heps hepsL hm hk0 hθ hcollision hn q

/-- The startup secant is a bound on the original posterior means. -/
theorem coarseTwoStart_starting_mean_secant (hp : MemLp id 2 prior) :
    ‖Channel.posteriorMean prior s (z true)-Channel.posteriorMean prior s (z false)‖≤
      768*L*‖z true-z false‖ := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hc := coarseTwoStart_chord_startup_secant cρ prior hJ s h Cstar eps L b d1 z m
    hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q hp
  have h1 := channelMean_coarseTwoStartChord_startup prior s z 1
  have h0 := channelMean_coarseTwoStartChord_startup prior s z 0
  simp only [one_smul,sub_self,zero_smul,zero_add] at h1
  simp only [zero_smul,sub_zero,one_smul,add_zero] at h0
  rw [h1,h0,←map_sub,realEuclideanComplexification.norm_map] at hc
  exact hc

end SqrtDiffusion.RhoJ.ExpG

