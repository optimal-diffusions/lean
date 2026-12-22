import SqrtDiffusion.CurrentUpper.SourceNativeNoise
import SqrtDiffusion.CurrentUpper.SourceGridDraw

/-! Both the native projected tape and the augmented candidate arrays have
the same selected finite recording kernel, with the actual incoming cache. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.NovemberGridPadding.SinglePath
variable {d N J NP : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

def sourceFiniteRecorder (c : ProgramConfig) (score : ℝ → X → X)
    (v : (State N X × Level J) × (Fin NP → X)) : SourceGridData d NP:=
  (SqrtDiffusion.Oracle.normalizedField score (uniformClock c.a c.b v.1.1.1) v.1.1.2,v.2)

theorem measurable_sourceFiniteRecorder (c : ProgramConfig) (score : ℝ → X → X)
    (hs : Measurable (Function.uncurry score)) :
    Measurable (sourceFiniteRecorder (N:=N) (J:=J) (NP:=NP) c score):=by
  have ht : Measurable (fun v : (State N X × Level J) × (Fin NP → X) => uniformClock c.a c.b v.1.1.1):=
    (measurable_of_countable (uniformClock (N:=N) c.a c.b)).comp measurable_fst.fst.fst
  exact ((SqrtDiffusion.Oracle.measurable_normalizedField hs).comp (ht.prodMk measurable_fst.fst.snd)).prodMk measurable_snd

def sourceFiniteRecording (c : ProgramConfig) (score : ℝ → X → X)
    (hs : Measurable (Function.uncurry score)) : Kernel (State N X × Level J) (SourceGridData d NP):=
  seededReadout (Measure.pi (fun _ : Fin NP => stdGaussian X)) (sourceFiniteRecorder c score)
    (measurable_sourceFiniteRecorder c score hs)
instance (c : ProgramConfig) (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    IsMarkovKernel (sourceFiniteRecording (N:=N) (J:=J) (NP:=NP) c score hs):=by unfold sourceFiniteRecording; infer_instance

def sourceProjectedRecorder (c : ProgramConfig) (m : ℕ) (score : ℝ → X → X)
    (v : (State N X × Level J) × (ℕ → X)) : SourceGridData d NP:=
  sourceFiniteRecorder c score (v.1,sourceNativeNoiseProjection m NP v.2)

theorem measurable_sourceProjectedRecorder (c : ProgramConfig) (m : ℕ) (score : ℝ → X → X)
    (hs : Measurable (Function.uncurry score)) :
    Measurable (sourceProjectedRecorder (N:=N) (J:=J) (NP:=NP) c m score):=
  (measurable_sourceFiniteRecorder c score hs).comp
    (measurable_fst.prodMk ((measurable_sourceNativeNoiseProjection _ _).comp measurable_snd))

theorem sourceProjectedRecording_eq (c : ProgramConfig) (m : ℕ) (score : ℝ → X → X)
    (hs : Measurable (Function.uncurry score)) :
    seededReadout (nativeNodalLaw d) (sourceProjectedRecorder (N:=N) (J:=J) (NP:=NP) c m score)
      (measurable_sourceProjectedRecorder c m score hs)=sourceFiniteRecording c score hs := by
  apply Kernel.ext
  intro v
  rw [seededReadout_apply,sourceFiniteRecording,seededReadout_apply]
  rw [←sourceNativeNoiseProjection_law m NP]
  exact (Measure.map_map (μ:=nativeNodalLaw d) (f:=sourceNativeNoiseProjection m NP)
    (g:=fun w => sourceFiniteRecorder c score (v,w))
    ((measurable_sourceFiniteRecorder c score hs).comp measurable_prodMk_left)
    (measurable_sourceNativeNoiseProjection m NP)).symm

theorem sourceCandidateRecording_eq (c : ProgramConfig) (score : ℝ → X → X)
    (hs : Measurable (Function.uncurry score)) :
    seededReadout (sourceGridNoiseLaw d J NP) (sourceGridRecorder c score)
      (measurable_sourceGridRecorder c score hs)=sourceFiniteRecording (N:=N) c score hs := by
  apply Kernel.ext
  intro v
  rw [seededReadout_apply,sourceFiniteRecording,seededReadout_apply]
  rw [←sourceGridNoiseLaw_eval d J NP v.2]
  exact (Measure.map_map (μ:=sourceGridNoiseLaw d J NP) (f:=fun w => w v.2)
    (g:=fun w => sourceFiniteRecorder c score (v,w))
    ((measurable_sourceFiniteRecorder c score hs).comp measurable_prodMk_left) (measurable_pi_apply v.2)).symm

end SqrtDiffusion.CurrentUpper
