import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliaryInjectivity
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliarySegmentDensity
import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryHistory
import Mathlib.MeasureTheory.Function.Jacobian
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoStar.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryInduction
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryStep
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryBase
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryPrefix
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryDisplacement
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.Predictor.RhoStar.CoarseHullReal
import SqrtDiffusion.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliaryDensityRemainder
import SqrtDiffusion.Predictor.RhoStar.CoarseScalarTrace
import SqrtDiffusion.Predictor.RhoStar.CoarseRealCovarianceTrace
import SqrtDiffusion.Predictor.RhoStar.CoarseRealMoment
import SqrtDiffusion.Predictor.RhoStar.CoarseRealJeffreysTime
import SqrtDiffusion.Predictor.RhoStar.CoarseRealJeffreys
import SqrtDiffusion.Predictor.RhoStar.CoarseHullLikelihoodBound
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDensity
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliarySegment
import SqrtDiffusion.Predictor.RhoStar.CoarseInjectivitySuppliers
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.Predictor.RhoStar.CoarseFrobeniusCovariance
import SqrtDiffusion.Predictor.RhoStar.CoarseAllAuxiliaryCoefficient
import SqrtDiffusion.Predictor.RhoStar.CoarseComplexJacobianInduction
import SqrtDiffusion.Predictor.RhoStar.CoarseComplexDerivativeBound
import SqrtDiffusion.Predictor.RhoStar.CoarseComplexFieldDerivative
import SqrtDiffusion.Predictor.RhoStar.PanelLocalAnalyticIntegral
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliarySignedTraceBound
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliarySignedTrace
import SqrtDiffusion.Predictor.RhoStar.CoarseComplexTraceBound
import SqrtDiffusion.Predictor.RhoStar.ComplexTimeDenominator
import SqrtDiffusion.Predictor.RhoStar.CoarseComplexTraceData
import SqrtDiffusion.Predictor.RhoStar.CoarseWeightedRadial
import SqrtDiffusion.Predictor.RhoStar.CoarseHullJeffreys
import SqrtDiffusion.Predictor.RhoStar.CoarseWeightedKL
import SqrtDiffusion.Predictor.RhoStar.CoarseComplexScalarTrace
import SqrtDiffusion.Predictor.RhoStar.CoarseComplexCorrection
import SqrtDiffusion.Predictor.RhoStar.CoarseHullScalarTrace
import SqrtDiffusion.Predictor.RhoStar.CoarseHullAbsoluteMoments
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartCoefficientStability
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartCoefficientRecurrence
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartCoefficientGeometry
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartContinuationRebase
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartSecantReal
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartSecant
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartChordDerivative
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartHullIdentification
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartHull
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartComparison
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartVertexCertificates
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartFamily
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliaryCollision
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartChordMoments
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartChord
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartDensityIdentification
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartOffsetStartup
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartOffsetControl
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartOffsetData
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartResidualMoment
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartCommonCentre
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartCrossDisplacement
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartMomentInputs
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartNaturalParameter
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartCovariance
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartCovarianceCore
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartSecondMoment
import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliarySegmentChangeOfVariables
import SqrtDiffusion.Predictor.RhoStar.Basic
import SqrtDiffusion.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Genuine whole-segment change of variables on a measurable set of certified starting points -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Parameters
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior)≠∞)
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (m : ℕ) (hm : m≤J)
variable (S : Set (EuclideanSpace ℝ ι)) (hS : MeasurableSet S)
  (hSg : ∀ x ∈ S, RhoGood cρ prior hJ s h Cstar eps L b d1 x m)
include hprior p h3 hC heps hepsL hm hS hSg

omit [DecidableEq ι] in
/-- The actual auxiliary image of the literal measurable-start keep set is measurable. -/
theorem coarseAuxiliarySegment_kept_image_measurable 
    (k : Fin J) (hk : k.val≤m) (a : HullIndex J) (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1) :
    MeasurableSet ((coarseAuxiliarySegment cρ prior hJ s h Cstar (k,a) θ) ''
      S) := by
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

end SqrtDiffusion.RhoStar
