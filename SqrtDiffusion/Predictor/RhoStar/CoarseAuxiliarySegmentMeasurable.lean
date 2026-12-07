import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliarySegmentDensity
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliaryDensityRemainder
import SqrtDiffusion.Predictor.RhoStar.CoarseScalarTrace
import SqrtDiffusion.Predictor.RhoStar.CoarseRealCovarianceTrace
import SqrtDiffusion.Predictor.RhoStar.CoarseRealMoment
import SqrtDiffusion.Predictor.RhoStar.CoarseRealJeffreysTime
import SqrtDiffusion.Predictor.RhoStar.CoarseRealJeffreys
import SqrtDiffusion.Predictor.RhoStar.CoarseHullHellinger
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
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryClosure
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryHellinger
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
import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliarySegmentMeasurable
import SqrtDiffusion.Predictor.RhoStar.Basic
import SqrtDiffusion.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Joint parameter/start measurability of the actual auxiliary segment and Jacobian -/
noncomputable section
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open MeasureTheory
open Posterior
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hp : MemLp id 2 prior) (hJ : 2≤J) (s h Cstar : ℝ) (k : Fin J × HullIndex J)
include hp

theorem continuous_coarseAuxiliarySegment_joint :
    Continuous (fun p : ℝ×EuclideanSpace ℝ ι => coarseAuxiliarySegment cρ prior hJ s h Cstar k p.1 p.2) :=
  ((continuous_eulerMap prior hp s (3*h)).comp continuous_snd).add
    (continuous_fst.smul ((continuous_coarseAuxPerturbation cρ prior hJ s h Cstar hp k).comp continuous_snd))

theorem measurable_coarseAuxiliarySegment_joint :
    Measurable (fun p : ℝ×EuclideanSpace ℝ ι => coarseAuxiliarySegment cρ prior hJ s h Cstar k p.1 p.2) :=
  (continuous_coarseAuxiliarySegment_joint cρ prior hp hJ s h Cstar k).measurable

theorem measurable_coarseAuxiliarySegment (θ : ℝ) :
    Measurable (coarseAuxiliarySegment cρ prior hJ s h Cstar k θ) :=
  (measurable_coarseAuxiliarySegment_joint cρ prior hp hJ s h Cstar k).comp (measurable_const.prodMk measurable_id)

theorem measurable_coarseAuxiliarySegmentDeriv (θ : ℝ) :
    Measurable (coarseAuxiliarySegmentDeriv cρ prior hJ s h Cstar k θ) := by
  have hm : Measurable (fderiv ℝ (coarseAuxiliarySegment cρ prior hJ s h Cstar k θ)) := measurable_fderiv ℝ _
  convert hm using 1
  funext x
  exact (hasFDerivAt_coarseAuxiliarySegment cρ prior hJ s h Cstar hp k θ x).fderiv.symm

end SqrtDiffusion.RhoStar
