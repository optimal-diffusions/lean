import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliarySegmentChangeOfVariables
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliarySegmentMeasurable
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliarySegmentDensity
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliaryDensityRemainder
import SqrtDiffusion.Predictor.RhoStar.CoarseScalarTrace
import SqrtDiffusion.Predictor.RhoStar.CoarseRealCovarianceTrace
import SqrtDiffusion.Predictor.RhoStar.CoarseRealMoment
import SqrtDiffusion.Predictor.RhoStar.CoarseRealJeffreysTime
import SqrtDiffusion.Predictor.RhoStar.CoarseRealJeffreys
import SqrtDiffusion.Predictor.RhoStar.CoarseHullLikelihoodBound
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDensity
import SqrtDiffusion.Predictor.RhoStar.CoarseHullReal
import SqrtDiffusion.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDomain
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
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliaryInjectivity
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
import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliarySegmentDomination
import SqrtDiffusion.Predictor.RhoStar.Basic
import SqrtDiffusion.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Actual unnormalized channel-law domination along every retained auxiliary segment -/
noncomputable section
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open MeasureTheory Set
open Posterior Predictor Parameters
open scoped ENNReal
variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem map_withDensity_mul_comp (μ : Measure (EuclideanSpace ℝ ι))
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (w q : EuclideanSpace ℝ ι → ℝ≥0∞)
    (hf : Measurable f) (hw : Measurable w) (hq : Measurable q) :
    (μ.withDensity (fun x => w x*q (f x))).map f=((μ.withDensity w).map f).withDensity q := by
  ext B hB
  rw [Measure.map_apply hf hB,withDensity_apply _ (hf hB),withDensity_apply _ hB,
    setLIntegral_map hB hq hf]
  exact (setLIntegral_withDensity_eq_setLIntegral_mul μ hw (hq.comp hf) (hf hB)).symm

variable [DecidableEq ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hprior : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≠∞)
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (m : ℕ) (hm : m≤J)
variable (S : Set (EuclideanSpace ℝ ι)) (hS : MeasurableSet S)
  (hSg : ∀ x ∈ S, RhoGood cρ prior hJ s h Cstar eps L b d1 x m)
include hprior p h3 hC heps hepsL hm hS hSg

/-- The original restricted input is a subprobability, never normalized by its mass. -/
theorem coarseAuxiliarySegment_kept_outputLaw_le
    (k : Fin J) (hk : k.val≤m) (a : HullIndex J) (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1) :
    ((Channel.outputLaw prior s).restrict
      (S)).map
        (coarseAuxiliarySegment cρ prior hJ s h Cstar (k,a) θ)≤
      ENNReal.ofReal (Real.exp (3/2)) • Channel.outputLaw prior (s+3*h) := by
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

end SqrtDiffusion.RhoStar
