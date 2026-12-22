import SqrtDiffusion.CurrentUpper.SourceGridDraw
import SqrtDiffusion.November.PersistenceRecordedTrace

/-! The source finite-tape rows realized on one genuine reverse diffusion.
The recording below uses chronological fresh rows; deterministic-site arrays
require the additional reindexing supplied separately. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.Algorithm.V3Sampler
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector SqrtDiffusion.November
open scoped ENNReal

variable {d N J q NP : ℕ}
variable (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
variable (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
variable {D : ℝ} (hD : 0≤D)
variable (hmom : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
variable (heta : 0≤c.eta)

def sourcePhysicalGrid : (EuclideanSpace ℝ (Fin d) × VectorPath c.a c.b (Fin d)) →
    Path N (EuclideanSpace ℝ (Fin d)) :=
  sampleGrid (uniformClock c.a c.b) (panelProc prior hD hmom heta hab.le id)

theorem measurable_sourcePhysicalGrid : Measurable (sourcePhysicalGrid (N:=N) c hab prior hD hmom heta) := by
  apply Measurable.of_eval
  intro i
  exact (ContinuousMap.measurable_eval _).comp (measurable_reverseSolutionPath prior hD hmom heta hab.le)

theorem sourcePhysicalGrid_actual
    (w : EuclideanSpace ℝ (Fin d) × VectorPath c.a c.b (Fin d)) (i : Site N) :
    sourcePhysicalGrid c hab prior hD hmom heta w i=
      reverseSolutionPath prior hD hmom heta hab.le w ⟨uniformClock c.a c.b i,uniformClock_mem hN hab.le i⟩ :=
  panelProc_of_mem prior hD hmom heta hab.le id (uniformClock_mem hN hab.le i) w

theorem sourceGrid_recorded_physical_law
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hs : Measurable (Function.uncurry score))
    (pad : Draw J (SourceGridData d NP)) (n : ℕ) :
    let dr:=sourceGridDraw c (N:=N) (J:=J) (q:=q) (NP:=NP) score
    let τ:=(probeLaw (ι:=Fin d) q).prod (sourceGridNoiseLaw d J NP)
    let T:=Measure.infinitePi (fun _ : ℕ => τ)
    let selector:=seededReadout (probeLaw (ι:=Fin d) q) (c.nativeSelector score)
      (c.nativeSelector_measurable hab hN score hs)
    let predictor:=seededReadout (sourceGridNoiseLaw d J NP) (sourceGridRecorder c score)
      (measurable_sourceGridRecorder c score hs)
    MeasurePreserving (fun w => recorded dr pad (sourcePhysicalGrid c hab prior hD hmom heta w.1,w.2) n)
      ((analyticPanelBase prior hab.le).prod T)
      (exactLaw selector predictor pad
        (pairRows (analyticPanelGridKernel prior (a:=c.a) (b:=c.b) hD hmom heta N))
        (initialMarginal (analyticPanelGridLaw prior hD hmom heta hab.le N)) n) := by
  intro dr τ T selector predictor
  exact persistence_recorded_physical_law (analyticPanelBase prior hab.le)
    (sourcePhysicalGrid c hab prior hD hmom heta) (measurable_sourcePhysicalGrid c hab prior hD hmom heta)
    dr pad (measurable_sourceGridDraw c hab hN score hs) T τ (freshCuts_infinitePi τ)
    (analyticPanelGridKernel prior (a:=c.a) (b:=c.b) hD hmom heta N)
    (analyticPanelGrid_markov prior hD hmom heta hab.le hN)
    (analyticPanelGrid_diagonal prior hD hmom heta hab.le hN) selector predictor
    (fun x _ => sourceGridDraw_row c hab hN score hs x) n

theorem sourceGrid_visited_state
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pad : Draw J (SourceGridData d NP))
    (w : (EuclideanSpace ℝ (Fin d) × VectorPath c.a c.b (Fin d)) ×
      (ℕ → (Fin q → EuclideanSpace ℝ (Fin d)) × SourceGridNoise d J NP)) (n : ℕ) :
    let dr:=sourceGridDraw c score
    let v:=(sourcePhysicalGrid c hab prior hD hmom heta w.1,w.2)
    (stateAt n (recorded dr pad v n)).2=
      reverseSolutionPath prior hD hmom heta hab.le w.1
        ⟨uniformClock c.a c.b (siteRun dr pad v n),uniformClock_mem hN hab.le _⟩ := by
  intro dr v
  rw [stateAt_recorded]
  exact sourcePhysicalGrid_actual c hab hN prior hD hmom heta w.1 _

end SqrtDiffusion.CurrentUpper
