import SqrtDiffusion.CurrentUpper.SourceQueryKernels
import SqrtDiffusion.CurrentUpper.SourceFinitePredictorFields

/-! The actual finite-data endpoint kernel is the literal physical source
corrector probability, with its original predictor point and force. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper.SourceQueryProblem
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceQueryProblem S d prior)

def localPoint (l : P.KernelLabels) : ℝ → EuclideanSpace ℝ (Fin d):=
  sourceFinitePoint P.mesh P.weights P.cells P.s P.tilt P.score l

def localMean (l : P.KernelLabels) : ℝ → EuclideanSpace ℝ (Fin d):=
  sourceCurveMean P.eta l.2.1 (P.localPoint l)

theorem localPoint_measurable (l : P.KernelLabels) : Measurable (P.localPoint l):=by
  have hraw:=(measurable_sourceFinitePredictorFields (NP:=P.nodeCount) P.mesh P.weights P.cells P.s P.tilt
    P.weights_continuous P.score P.score_measurable).1
  have hpair : Measurable (fun t : ℝ => (l,t)):=measurable_prodMk_left
  have hcomp:=hraw.comp hpair
  exact hcomp

theorem localForce_measurable (l : P.KernelLabels) : Measurable (P.localForce l):=by
  have hraw:=measurable_sourceFiniteForce (NP:=P.nodeCount) P.mesh P.weights P.cells P.s P.tilt P.eta
    P.weights_continuous P.score P.score_measurable
  have hpair : Measurable (fun t : ℝ => (l,t)):=measurable_prodMk_left
  have hcomp:=hraw.comp hpair
  exact hcomp

theorem localMean_measurable (l : P.KernelLabels) : Measurable (P.localMean l):=
  measurable_sourceCurveMean P.eta l.2.1 _ (P.localPoint_measurable l)

def localCorrectorProbability (l : P.KernelLabels) : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)):=
  correctorScoreProbability d (Nat.ceil (2*P.ell)) P.s P.eta (256*P.tolerance) P.h P.hh.le
    (P.localMean l) (P.localMean_measurable l) (P.localForce l) (P.localForce_measurable l) P.score P.score_measurable

theorem localCorrectorKernel_eq_probability (l : P.KernelLabels) :
    P.localCorrectorKernel l=(P.localCorrectorProbability l : Measure (EuclideanSpace ℝ (Fin d))) :=
  sourceFiniteCorrectorKernel_apply P.mesh P.weights P.cells P.s P.tilt P.eta (256*P.tolerance) P.h P.hh.le
    P.weights_continuous (Nat.ceil (2*P.ell)) P.score P.score_measurable l P.mesh_time_zero P.mesh_time_strict

end SqrtDiffusion.CurrentUpper.SourceQueryProblem
