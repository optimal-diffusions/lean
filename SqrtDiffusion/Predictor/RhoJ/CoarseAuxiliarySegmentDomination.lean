import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliarySegmentChangeOfVariables
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliarySegmentMeasurable
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliarySegmentDensity
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliaryDensityRemainder
import SqrtDiffusion.Predictor.RhoJ.CoarseScalarTrace
import SqrtDiffusion.Predictor.RhoJ.CoarseRealCovarianceTrace
import SqrtDiffusion.Predictor.RhoJ.CoarseRealMoment
import SqrtDiffusion.Predictor.RhoJ.CoarseRealJeffreysTime
import SqrtDiffusion.Predictor.RhoJ.CoarseRealJeffreys
import SqrtDiffusion.Predictor.RhoJ.CoarseHullLikelihoodBound
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDensity
import SqrtDiffusion.Predictor.RhoJ.CoarseHullReal
import SqrtDiffusion.Predictor.RhoJ.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoJ.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDomain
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
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliaryInjectivity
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
import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliarySegmentDomination
import SqrtDiffusion.Predictor.RhoJ.Basic
import SqrtDiffusion.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # Actual unnormalized channel-law domination along every retained auxiliary segment -/
noncomputable section
namespace SqrtDiffusion.RhoJ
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
variable [RhoJOK J cρ]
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

end SqrtDiffusion.RhoJ
