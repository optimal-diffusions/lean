import SqrtDiffusion.CurrentUpper.SourceAugmentedRows
import SqrtDiffusion.CurrentUpper.SourceSiteRealization
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! A source decision recording retains the selector bank and every candidate
predictor array. Disintegration supplies only the formal selector/recorder
factorization; no data are discarded from the joint decision law. -/
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4000
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {d N J q NP : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

def sourceRawDraw (c : ProgramConfig) (score : ℝ → X → X)
    (v : State N X × SourceAugmentedNoise d J q NP) : Draw J (SourceAugmentedNoise d J q NP):=
  (c.nativeSelector score (v.1,v.2.1),v.2)

theorem measurable_sourceRawDraw (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    Measurable (sourceRawDraw (N:=N) (J:=J) (q:=q) (NP:=NP) c score):=
  ((c.nativeSelector_measurable hab hN score hs).comp
    (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd

def sourceRawRecording (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    Kernel (State N X) (Draw J (SourceAugmentedNoise d J q NP)):=
  seededReadout (sourceAugmentedNoiseLaw d J q NP) (sourceRawDraw c score)
    (measurable_sourceRawDraw c hab hN score hs)

instance (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    IsMarkovKernel (sourceRawRecording (N:=N) (J:=J) (q:=q) (NP:=NP) c hab hN score hs):=by
  unfold sourceRawRecording
  infer_instance

theorem sourceRawDraw_row (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) (x : State N X) :
    (sourceAugmentedNoiseLaw d J q NP).map (fun w => sourceRawDraw c score (x,w))=
      ((sourceRawRecording (J:=J) (q:=q) (NP:=NP) c hab hN score hs).fst ⊗ₖ
        (sourceRawRecording (J:=J) (q:=q) (NP:=NP) c hab hN score hs).condKernel) x:=by
  rw [Kernel.disintegrate]
  exact (seededReadout_apply _ _ _ x).symm

theorem sourceRaw_site_physical_law (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (prior : Measure X) [IsProbabilityMeasure prior] {D : ℝ} (hD : 0≤D)
    (hmom : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D) (heta : 0≤c.eta)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) (n : ℕ) :
    let dr:=sourceRawDraw (N:=N) (J:=J) (q:=q) (NP:=NP) c score
    let tau:=sourceAugmentedNoiseLaw d J q NP
    let tapes:=Measure.infinitePi (fun _ : ℕ => tau)
    let row:=sourceRawRecording (N:=N) (J:=J) (q:=q) (NP:=NP) c hab hN score hs
    MeasurePreserving (fun w => siteIndexedRecorded dr 0 (sourcePhysicalGrid c hab prior hD hmom heta w.1,w.2) n)
      ((analyticPanelBase prior hab.le).prod tapes)
      (exactLaw row.fst row.condKernel 0
        (pairRows (analyticPanelGridKernel prior (a:=c.a) (b:=c.b) hD hmom heta N))
        (initialMarginal (analyticPanelGridLaw prior hD hmom heta hab.le N)) n):=by
  intro dr tau tapes row
  exact siteIndexed_recorded_physical_law (analyticPanelBase prior hab.le)
    (sourcePhysicalGrid c hab prior hD hmom heta) (measurable_sourcePhysicalGrid c hab prior hD hmom heta)
    dr 0 (measurable_sourceRawDraw c hab hN score hs) tapes tau (freshCuts_infinitePi tau)
    (analyticPanelGridKernel prior (a:=c.a) (b:=c.b) hD hmom heta N)
    (analyticPanelGrid_markov prior hD hmom heta hab.le hN)
    (analyticPanelGrid_diagonal prior hD hmom heta hab.le hN) row.fst row.condKernel
    (fun x _ => sourceRawDraw_row c hab hN score hs x) n

end SqrtDiffusion.CurrentUpper
