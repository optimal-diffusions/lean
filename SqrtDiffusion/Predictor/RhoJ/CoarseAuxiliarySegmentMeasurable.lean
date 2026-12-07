import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliarySegmentDensity
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliaryDensityRemainder
import SqrtDiffusion.Predictor.RhoJ.CoarseScalarTrace
import SqrtDiffusion.Predictor.RhoJ.CoarseRealCovarianceTrace
import SqrtDiffusion.Predictor.RhoJ.CoarseRealMoment
import SqrtDiffusion.Predictor.RhoJ.CoarseRealJeffreysTime
import SqrtDiffusion.Predictor.RhoJ.CoarseRealJeffreys
import SqrtDiffusion.Predictor.RhoJ.CoarseHullHellinger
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
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryClosure
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryHellinger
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
import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliarySegmentMeasurable
import SqrtDiffusion.Predictor.RhoJ.Basic
import SqrtDiffusion.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # Joint parameter/start measurability of the actual auxiliary segment and Jacobian -/
noncomputable section
namespace SqrtDiffusion.RhoJ
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open MeasureTheory
open Posterior
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable [RhoJOK J cρ]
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

end SqrtDiffusion.RhoJ
