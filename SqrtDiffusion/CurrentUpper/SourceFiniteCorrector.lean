import SqrtDiffusion.CurrentUpper.SourceNativeVisit
import SqrtDiffusion.Algorithm.DigestionRightSampler
import SqrtDiffusion.CurrentUpper.SourceGridDraw

/-! A total measurable endpoint kernel from the literal recorded finite
predictor data. The physical corrector seed remains private. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Algorithm.Execution ScoreProgram SqrtDiffusion.Algorithm.Digestion
open SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Corrector.November SqrtDiffusion.Corrector.RemainingDrift
open SqrtDiffusion.Simulation.OneCoin
variable {d r NP : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)
abbrev SourceFiniteLabels (d NP : ℕ):=EuclideanSpace ℝ (Fin d) × SourceGridData d NP

def sourceFiniteReady (m : NodalMesh r) (w : CellWeights m) (cells : ℕ) (s a : ℝ)
    (hw : ∀ j,Continuous (w.weight j)) : ReadyVisit d r (SourceFiniteLabels d NP) where
  mesh:=m
  weights:=w
  cells:=cells
  z:=Prod.fst
  cache:=fun l => l.2.1
  s:=fun _ => s
  precision:=fun _ => a
  noise:=fun l => sourcePhysicalNodeNoise m (sourceFiniteNoise l.2.2)
  mz:=measurable_fst
  mc:=measurable_snd.fst
  ms:=measurable_const
  ma:=measurable_const
  mnoise i:=by
    unfold sourcePhysicalNodeNoise sourceFiniteNoise
    split
    next hi => exact (measurable_pi_apply _).comp measurable_snd.snd
    next => exact measurable_const
  mweight:=hw

def sourceFiniteCorrectorKernel (m : NodalMesh r) (w : CellWeights m) (cells : ℕ)
    (s a eta R H : ℝ) (hH : 0≤H) (hw : ∀ j,Continuous (w.weight j)) (n : ℕ)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    Kernel (SourceFiniteLabels d NP) X:=
  seededReadout (seedLaw d n) ((sourceFiniteReady m w cells s a hw).rightReadout n score eta R H hH)
    ((sourceFiniteReady m w cells s a hw).rightReadout_measurable n score hs eta R H hH)

instance (m : NodalMesh r) (w : CellWeights m) (cells : ℕ)
    (s a eta R H : ℝ) (hH : 0≤H) (hw : ∀ j,Continuous (w.weight j)) (n : ℕ)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    IsMarkovKernel (sourceFiniteCorrectorKernel (NP:=NP) m w cells s a eta R H hH hw n score hs):=by
  unfold sourceFiniteCorrectorKernel
  infer_instance

theorem sourceFiniteCorrectorKernel_apply (m : NodalMesh r) (w : CellWeights m) (cells : ℕ)
    (s a eta R H : ℝ) (hH : 0≤H) (hw : ∀ j,Continuous (w.weight j)) (n : ℕ)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) (l : SourceFiniteLabels d NP)
    (hzero : m.time 0=0) (hclock : ∀ i,m.time i<m.time (i+1)) :
    sourceFiniteCorrectorKernel m w cells s a eta R H hH hw n score hs l=
      (seedLaw d n).map (fun seed =>
        let O:=sourceFiniteNodalOracle m s a l.2.1 (SqrtDiffusion.Oracle.normalizedField score) l.2.2
        let force:=boundedGuideForce eta l.2.1 (sourceRightGlue m.time (causalVelocity m w l.1 l.2.1 O) 0 cells)
        let gamma:=sourceCurveMean eta l.2.1 (sourceRightGlue m.time (causalPoint m w l.1 l.2.1 O) l.1 cells)
        (run score (correctorScoreProgram d n s eta R H gamma force seed)).1) := by
  rw [sourceFiniteCorrectorKernel,seededReadout_apply]
  apply Measure.map_congr
  exact .of_forall fun seed => sourceNativeVisit_value m w cells s a eta R H hH l.1 l.2.1
    (sourceFiniteNoise l.2.2) seed score hzero hclock

end SqrtDiffusion.CurrentUpper
