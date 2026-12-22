import SqrtDiffusion.CurrentUpper.SourceQueryNativeIdentities
import SqrtDiffusion.CurrentUpper.SourceFiniteAuxiliary

/-! Literal selected-step kernel data at one original source query problem.
All labels retain start, actual cached mean and chronological paid noise. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper.SourceQueryProblem
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.NovemberGridPadding.SinglePath
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceQueryProblem S d prior)
local notation "X" => EuclideanSpace ℝ (Fin d)

abbrev KernelLabels:=SourceFiniteLabels d P.nodeCount

def weights : CellWeights P.mesh:=squareWeights P.h P.config.m P.config.Jp P.config.r
  ((S.source.source.tuning.mesh P.heta P.heta_one).2.2.1)
  ((S.source.source.tuning.mesh P.heta P.heta_one).2.2.2.1)

def cells : ℕ:=(P.config.Jp+1)*P.config.m

theorem weights_continuous (j : Fin (P.config.r+1)) : Continuous (P.weights.weight j):=
  continuous_iff_continuousAt.mpr fun x => ((squareBasis j).hasDerivAt x).continuousAt

def localForce : P.KernelLabels → ℝ → X:=
  sourceFiniteForce P.mesh P.weights P.cells P.s P.tilt P.eta P.score

def localAuxiliaryDrift : P.KernelLabels → ℝ → X → X:=
  sourceAuxiliaryDrift prior P.s P.eta (256*P.tolerance) P.localForce P.score

def localCorrectorKernel : Kernel P.KernelLabels X:=
  sourceFiniteCorrectorKernel P.mesh P.weights P.cells P.s P.tilt P.eta (256*P.tolerance) P.h P.hh.le
    P.weights_continuous (Nat.ceil (2*P.ell)) P.score P.score_measurable

instance : IsMarkovKernel P.localCorrectorKernel:=by unfold localCorrectorKernel; infer_instance

def selectedKernelLabel (p : X×(Fin P.nodeCount → X)) : P.KernelLabels:=(p.1,P.cache p.1,p.2)

theorem exists_localAuxiliaryKernel :
    ∃ K : Kernel P.KernelLabels X,IsMarkovKernel K ∧
      ∀ l,∀ (nu : Measure (Unit×VectorPath P.s (P.s+P.h) (Fin d)))
        (B Z : Unit×VectorPath P.s (P.s+P.h) (Fin d) → VectorPath 0 P.h (Fin d)),
        IsWeakAdditiveSolution P.hh.le P.eta l.1 (P.localAuxiliaryDrift l)
          (localExactFiltration P.s P.h P.hh.le) nu B Z →
        K l=nu.map (fun omega => Z omega ⟨P.h,P.hh.le,le_rfl⟩) :=
  exists_sourceFiniteAuxiliary prior P.hDprior P.moment P.mesh P.weights P.cells P.s P.tilt P.eta
    (256*P.tolerance) P.h P.heta P.hh.le (by unfold tolerance; positivity) P.weights_continuous P.score P.score_measurable

end SqrtDiffusion.CurrentUpper.SourceQueryProblem
