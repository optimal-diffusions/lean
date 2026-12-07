import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliaryInjectivity
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliarySegmentDensity
import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryHistory
import Mathlib.MeasureTheory.Function.Jacobian
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoJ.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryInduction
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryStep
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryBase
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryPrefix
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryDisplacement
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryRows
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryCoefficients
import SqrtDiffusion.Predictor.RhoJ.CoarseHullReal
import SqrtDiffusion.Predictor.RhoJ.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoJ.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDomain
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliaryDensityRemainder
import SqrtDiffusion.Predictor.RhoJ.CoarseScalarTrace
import SqrtDiffusion.Predictor.RhoJ.CoarseRealCovarianceTrace
import SqrtDiffusion.Predictor.RhoJ.CoarseRealMoment
import SqrtDiffusion.Predictor.RhoJ.CoarseRealJeffreysTime
import SqrtDiffusion.Predictor.RhoJ.CoarseRealJeffreys
import SqrtDiffusion.Predictor.RhoJ.CoarseHullLikelihoodBound
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDensity
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliarySegment
import SqrtDiffusion.Predictor.RhoJ.CoarseInjectivitySuppliers
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.Predictor.RhoJ.CoarseFrobeniusCovariance
import SqrtDiffusion.Predictor.RhoJ.CoarseAllAuxiliaryCoefficient
import SqrtDiffusion.Predictor.RhoJ.CoarseComplexJacobianInduction
import SqrtDiffusion.Predictor.RhoJ.CoarseComplexDerivativeBound
import SqrtDiffusion.Predictor.RhoJ.CoarseComplexFieldDerivative
import SqrtDiffusion.Predictor.RhoJ.PanelLocalAnalyticIntegral
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliarySignedTraceBound
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliarySignedTrace
import SqrtDiffusion.Predictor.RhoJ.CoarseComplexTraceBound
import SqrtDiffusion.Predictor.RhoJ.ComplexTimeDenominator
import SqrtDiffusion.Predictor.RhoJ.CoarseComplexTraceData
import SqrtDiffusion.Predictor.RhoJ.CoarseWeightedRadial
import SqrtDiffusion.Predictor.RhoJ.CoarseHullJeffreys
import SqrtDiffusion.Predictor.RhoJ.CoarseWeightedKL
import SqrtDiffusion.Predictor.RhoJ.CoarseComplexScalarTrace
import SqrtDiffusion.Predictor.RhoJ.CoarseComplexCorrection
import SqrtDiffusion.Predictor.RhoJ.CoarseHullScalarTrace
import SqrtDiffusion.Predictor.RhoJ.CoarseHullAbsoluteMoments
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartCoefficientStability
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartCoefficientRecurrence
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartCoefficientGeometry
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartContinuationRebase
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartSecantReal
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartSecant
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartChordDerivative
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartHullIdentification
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartHull
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartComparison
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartVertexCertificates
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartFamily
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliaryCollision
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartChordMoments
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartChord
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartDensityIdentification
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartOffsetStartup
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartOffsetControl
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartOffsetData
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartResidualMoment
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartCommonCentre
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartCrossDisplacement
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartMomentInputs
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartNaturalParameter
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartCovariance
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartCovarianceCore
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartSecondMoment
import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliarySegmentChangeOfVariables
import SqrtDiffusion.Predictor.RhoJ.Basic
import SqrtDiffusion.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # Genuine whole-segment change of variables on a measurable set of certified starting points -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SqrtDiffusion.RhoJ
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Parameters
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable [RhoJOK J cρ]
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

end SqrtDiffusion.RhoJ
