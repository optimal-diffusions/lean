import SqrtDiffusion.Predictor.RhoJ.ScheduleInstance
import SqrtDiffusion.ExpG.Algorithm.Execution.CoarseTwoRowChordControl
import SqrtDiffusion.ExpG.Algorithm.Execution.CoarseTwoStartOffsetControl
import SqrtDiffusion.ExpG.Algorithm.Execution.CoarseWeightedRadial
import SqrtDiffusion.ExpG.Algorithm.Execution.EulerNominalCertificates
import SqrtDiffusion.ExpG.Parameters.CoarseJeffreysBudget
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
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseAuxiliarySegmentDomination
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseAuxiliarySignedTraceBound
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseCandidateDensity
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseCandidatePushforward
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseCanonicalJeffreys
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseCompleteTrace
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseComplexCorrection
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseComplexDerivativeBound
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseComplexFieldDerivative
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseComplexJacobianInduction
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseComplexScalarTrace
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseComplexTraceBound
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseComplexTraceData
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseCovarianceTrace
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseDensityRemainder
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseFiniteContraction
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseFrobeniusCovariance
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseFrobeniusPrefix
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullAbsoluteMoments
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullBounds
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullDomain
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullJeffreys
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullLikelihoodBound
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullMoment
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullScalarTrace
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseInjectivity
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseInjectivitySuppliers
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseRealCovarianceTrace
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseRealJeffreys
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseRealJeffreysTime
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseRealMoment
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseScalarTrace
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseSignedDensity
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTimeJacobian
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryBase
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryClosure
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryCoefficients
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryHellinger
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryInduction
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryRows
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryStep
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoRowChordControl
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoRowFamily
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoRowSecant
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
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseVectorTrace
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseWeightedKL
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseWeightedRadial
import SqrtDiffusion.ExpG.Predictor.RhoJ.ExactCoarseRealMoment
import SqrtDiffusion.ExpG.Predictor.RhoJ.ExactComparison
import SqrtDiffusion.ExpG.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-!
# The `ρ_J` exact-score comparison under the schedule parameters

`prop:approximate-exact-counterpart` for a coarse interval of the approximate-score schedule
`eq:schedule` (admissible schedule data, `Parameters/SchedBridgeScales`): the scalar facts of the
chain (`CoarseTrajectoryScale`, `3h ≤ log 2`, `𝔏₂⁻² ≤ L_h`) come from the schedule bridge, and the
domination constants become absolute: `e` for the Euler look-ahead point, `e^{3/2}` for the
auxiliary points and their segments, and `e^{1 + 624 C(2) (C_0+1)^4}` for the candidate values.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.RhoJ
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution Posterior Parameters Predictor

variable {c : Constants} {data : ProblemData}
variable (D : SchedBridgeData c data) (Cstar : ℝ)
variable (cρ : ℝ) [RhoJOK D.common.J cρ]
variable (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior]
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≠ ∞)
variable (s h : ℝ)
variable (hD : D.Admissible) (hcal : CoarseTrajectoryCalibration c Cstar) (hC : 32 ≤ Cstar)
variable (hlo : D.hF ≤ h) (hhi : h ≤ D.hC)
variable (hθlo : thetaLo ≤ ϑ) (hθhi : ϑ ≤ 1 / 32)
variable (m : ℕ) (hm : m ≤ D.common.J)
variable (S : Set (EuclideanSpace ℝ (Fin data.d))) (hS : MeasurableSet S)
  (hSg : ∀ x ∈ S, RhoGood ϑ cρ prior D.common.two_le_J s h Cstar (1 / D.common.L2 ^ 2)
    (D.tolerance h) D.common.L2 D.common.d1 x m)
variable (μ : Measure (EuclideanSpace ℝ (Fin data.d))) (hμ : μ ≤ Channel.outputLaw prior s)

include hprior hD hcal hC hlo hhi hθlo hθhi hm hS hSg hμ in
/-- **`prop:approximate-exact-counterpart`(a) for the approximate-score schedule.** -/
theorem rhoJ_comparison_domination_schedule :
    (μ.restrict S).map (eulerMap prior s (3*h)) ≤
      ENNReal.ofReal (Real.exp 1) • Channel.outputLaw prior (s+3*h) ∧
    (∀ k : Fin D.common.J, k.val ≤ m → ∀ a : HullIndex D.common.J, ∀ θ ∈ Icc (0:ℝ) 1,
      (μ.restrict S).map (coarseAuxiliarySegment cρ prior D.common.two_le_J s h Cstar (k,a) θ) ≤
        ENNReal.ofReal (Real.exp (3/2)) • Channel.outputLaw prior (s+3*h)) ∧
    (∀ k : Fin D.common.J, k.val ≤ m → ∀ u ∈ Icc s (s+h),
      (μ.restrict S).map (canonicalCoarsePicard prior D.common.two_le_J s h (k.val+1) u) ≤
        ENNReal.ofReal (Real.exp (1+624*interpolationRemainderConstant 2*(c.C0+1)^4)) •
          Channel.outputLaw prior u) := by
  obtain ⟨hp0, h3, heps, hepsL⟩ := Algorithm.DirectApprox.schedBridge_coarse_source_guards D Cstar h hD hcal hC hlo hhi
  have hp := CoarseTrajectoryScale.mk' hp0 hθlo hθhi
  have hh : 0 < h := hp0.step_pos
  obtain ⟨hE, hA, hK⟩ := rhoJ_comparison_domination cρ prior hprior D.common.two_le_J s h Cstar
    (1 / D.common.L2 ^ 2) (D.tolerance h) D.common.L2 D.common.d1 hp h3 hC heps hepsL m hm S hS hSg μ hμ
  refine ⟨hE, hA, fun k hk u hu => (hK k hk u hu).trans ?_⟩
  refine Measure.le_iff.2 fun B hB => ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) _
  exact exactCoarseCandidate_exponent_le D.common hcal.2.1 hh (by linarith [hu.2])

end SqrtDiffusion.RhoJ.ExpG

