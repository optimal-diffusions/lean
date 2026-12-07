import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliarySegmentDomination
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
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseAuxiliarySegmentChangeOfVariables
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

/-! # Actual unnormalized channel-law domination along every retained auxiliary segment -/
noncomputable section
namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.RhoJ
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open MeasureTheory Set
open Posterior Predictor Parameters
open scoped ENNReal
variable {ι : Type*} [Fintype ι]

variable [DecidableEq ι] {J : ℕ}
variable [RhoJOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hprior : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≠∞)
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (m : ℕ) (hm : m≤J)
variable (S : Set (EuclideanSpace ℝ ι)) (hS : MeasurableSet S)
  (hSg : ∀ x ∈ S, RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 x m)
include hprior p h3 hC heps hepsL hm hS hSg

/-- The original restricted input is a subprobability, never normalized by its mass. -/
theorem coarseAuxiliarySegment_kept_outputLaw_le
    (k : Fin J) (hk : k.val≤m) (a : HullIndex J) (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1) :
    ((Channel.outputLaw prior s).restrict
      (S)).map
        (coarseAuxiliarySegment cρ prior hJ s h Cstar (k,a) θ)≤
      ENNReal.ofReal (Real.exp (3/2)) • Channel.outputLaw prior (s+3*h) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  let f := coarseAuxiliarySegment cρ prior hJ s h Cstar (k,a) θ
  let j := fun x => ENNReal.ofReal (coarseAuxiliarySegmentDeriv cρ prior hJ s h Cstar (k,a) θ x).det
  let q0 := fun x => ENNReal.ofReal (Channel.outputDensity prior s x)
  let qt := fun x => ENNReal.ofReal (Channel.outputDensity prior (s+3*h) x)
  let C := ENNReal.ofReal (Real.exp (3/2))
  have hp := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  have hf : Measurable f := measurable_coarseAuxiliarySegment cρ prior hp hJ s h Cstar (k,a) θ
  have hj : Measurable j := ENNReal.measurable_ofReal.comp
    (ContinuousLinearMap.continuous_det.measurable.comp
      (measurable_coarseAuxiliarySegmentDeriv cρ prior hp hJ s h Cstar (k,a) θ))
  have htime : Measurable (fun x : EuclideanSpace ℝ ι => (s+3*h,x)) := measurable_const.prodMk measurable_id
  have hqt : Measurable (fun x : EuclideanSpace ℝ ι => Channel.outputDensity prior (s+3*h) x) := by
    simpa only [Function.comp_def] using (Channel.measurable_outputDensity prior).comp htime
  have ht : Measurable qt := ENNReal.measurable_ofReal.comp hqt
  have hpoint : q0≤ᵐ[volume.restrict S] C • (fun x => j x*qt (f x)) := by
    filter_upwards [ae_restrict_mem hS] with x hx
    have hd := coarseAuxiliarySegment_density_le cρ prior hJ s h Cstar eps L b d1 x m (hSg x hx) p h3 hC heps hepsL hprior hm k hk a hθ
    have hdet := coarseAuxiliarySegment_det_pos cρ prior hJ s h Cstar eps L b d1 x m (hSg x hx) p h3 hC heps hepsL hm k hk a hθ
    have hd' : Channel.outputDensity prior s x≤Real.exp (3/2)*
        ((coarseAuxiliarySegmentDeriv cρ prior hJ s h Cstar (k,a) θ x).det*
          Channel.outputDensity prior (s+3*h) (f x)) := hd.trans_eq (by dsimp only [f]; ring)
    have he := ENNReal.ofReal_le_ofReal hd'
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le,ENNReal.ofReal_mul hdet.le] at he
    exact he
  have hmap : ((volume.restrict S).withDensity q0).map f≤
      C • ((volume.restrict S).withDensity (fun x => j x*qt (f x))).map f := by
    have hm : ((volume.restrict S).withDensity q0).map f≤
        ((volume.restrict S).withDensity (C • (fun x => j x*qt (f x)))).map f :=
      Measure.map_mono (withDensity_mono hpoint) hf
    have hs := withDensity_smul' (μ := volume.restrict S) C (fun x => j x*qt (f x))
      (show C≠∞ from ENNReal.ofReal_ne_top)
    rw [hs,Measure.map_smul C hf.aemeasurable] at hm
    exact hm
  have hjac := coarseAuxiliarySegment_kept_jacobian_pushforward cρ prior hprior hJ s h Cstar eps L b d1 p h3 hC heps hepsL m hm S hS hSg k hk a θ hθ
  have himg := coarseAuxiliarySegment_kept_image_measurable cρ prior hprior hJ s h Cstar eps L b d1 p h3 hC heps hepsL m hm S hS hSg k hk a θ hθ
  have heq : ((volume.restrict S).withDensity (fun x => j x*qt (f x))).map f=
      (Channel.outputLaw prior (s+3*h)).restrict (f '' S) := by
    rw [map_withDensity_mul_comp _ f j qt hf hj ht]
    change (((volume.restrict S).withDensity j).map f).withDensity qt=_
    rw [hjac,Channel.outputLaw_eq_withDensity,restrict_withDensity himg]
  rw [Channel.outputLaw_eq_withDensity,restrict_withDensity hS]
  exact hmap.trans (heq ▸ smul_le_smul_left C (Measure.restrict_le_self))

end SqrtDiffusion.RhoJ.ExpG

