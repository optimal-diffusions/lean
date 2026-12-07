import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliarySegmentChangeOfVariables
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.Execution.CoarseTwoStartOffsetControl
import SqrtDiffusion.ExpG.Algorithm.Execution.CoarseWeightedRadial
import SqrtDiffusion.ExpG.Algorithm.Execution.EulerNominalCertificates
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryTiltBudget
import SqrtDiffusion.ExpG.Parameters.CoarseTwoStartCovarianceBudget
import SqrtDiffusion.ExpG.Parameters.CoarseTwoStartOffsetBudget
import SqrtDiffusion.ExpG.Parameters.CoarseWeightedRadialBudget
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
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.RealHullJeffreys
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseAllAuxiliaryCoefficient
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseAuxiliaryCollision
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseAuxiliaryDensityRemainder
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseAuxiliaryInjectivity
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseAuxiliarySegment
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseAuxiliarySegmentDensity
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseAuxiliarySignedTraceBound
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseComplexCorrection
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseComplexDerivativeBound
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseComplexFieldDerivative
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseComplexJacobianInduction
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseComplexScalarTrace
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseComplexTraceBound
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseComplexTraceData
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseFrobeniusCovariance
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullAbsoluteMoments
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullBounds
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullDomain
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullJeffreys
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullLikelihoodBound
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullMoment
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullScalarTrace
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseInjectivitySuppliers
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseRealCovarianceTrace
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseRealJeffreys
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseRealJeffreysTime
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseRealMoment
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseScalarTrace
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
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartCoefficientRecurrence
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartCoefficientStability
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartCommonCentre
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartComparison
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartContinuationRebase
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
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartSecantReal
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartSecondMoment
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartVertexCertificates
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseWeightedKL
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseWeightedRadial
import SqrtDiffusion.ExpG.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # Genuine whole-segment change of variables on a measurable set of certified starting points -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.RhoJ
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Parameters
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable [RhoJOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior)≠∞)
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (m : ℕ) (hm : m≤J)
variable (S : Set (EuclideanSpace ℝ ι)) (hS : MeasurableSet S)
  (hSg : ∀ x ∈ S, RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 x m)
include hprior p h3 hC heps hepsL hm hS hSg

omit [DecidableEq ι] in
/-- The actual auxiliary image of the literal measurable-start keep set is measurable. -/
theorem coarseAuxiliarySegment_kept_image_measurable 
    (k : Fin J) (hk : k.val≤m) (a : HullIndex J) (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1) :
    MeasurableSet ((coarseAuxiliarySegment cρ prior hJ s h Cstar (k,a) θ) ''
      S) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hp := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  have hi := coarseAuxiliarySegment_injOn_goodPrefix cρ prior hJ s h Cstar eps L b d1 m p h3 hC heps hepsL hm hp k hk a θ hθ
  exact measurable_image_of_fderivWithin hS
    (fun x _ => (hasFDerivAt_coarseAuxiliarySegment cρ prior hJ s h Cstar hp (k,a) θ x).hasFDerivWithinAt)
    (hi.mono (fun x hx => hSg x hx))

/-- Exact unnormalized positive-Jacobian pushforward for the original auxiliary map.
The determinant is positive on the keep set only; the density is not globally simplified. -/
theorem coarseAuxiliarySegment_kept_jacobian_pushforward 
    (k : Fin J) (hk : k.val≤m) (a : HullIndex J) (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1) :
    ((volume.restrict
        (S)).withDensity
      (fun x => ENNReal.ofReal (coarseAuxiliarySegmentDeriv cρ prior hJ s h Cstar (k,a) θ x).det)).map
      (coarseAuxiliarySegment cρ prior hJ s h Cstar (k,a) θ) =
    volume.restrict ((coarseAuxiliarySegment cρ prior hJ s h Cstar (k,a) θ) ''
      S) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hp := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  have hi := coarseAuxiliarySegment_injOn_goodPrefix cρ prior hJ s h Cstar eps L b d1 m p h3 hC heps hepsL hm hp k hk a θ hθ
  have hweight : (fun x => ENNReal.ofReal (coarseAuxiliarySegmentDeriv cρ prior hJ s h Cstar (k,a) θ x).det) =ᵐ[
      volume.restrict (S)]
      (fun x => ENNReal.ofReal |(coarseAuxiliarySegmentDeriv cρ prior hJ s h Cstar (k,a) θ x).det|) := by
    filter_upwards [ae_restrict_mem hS] with x hx
    have hd := coarseAuxiliarySegment_det_pos cρ prior hJ s h Cstar eps L b d1 x m (hSg x hx) p h3 hC heps hepsL hm k hk a hθ
    change 0<(coarseAuxiliarySegmentDeriv cρ prior hJ s h Cstar (k,a) θ x).det at hd
    rw [abs_of_pos hd]
  rw [withDensity_congr_ae hweight]
  exact map_withDensity_abs_det_fderiv_eq_addHaar volume hS.nullMeasurableSet
    (fun x _ => (hasFDerivAt_coarseAuxiliarySegment cρ prior hJ s h Cstar hp (k,a) θ x).hasFDerivWithinAt)
    (hi.mono (fun x hx => hSg x hx))

end SqrtDiffusion.RhoJ.ExpG

