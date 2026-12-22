import SqrtDiffusion.CurrentUpper.SourceNativeSampler
import SqrtDiffusion.Algorithm.DigestionNativeHistoryLaw

/-! The same raw right-cell source sampler admits the full retained history
law, including its initial state, cache and predictor tape, and every padded
endpoint. Cclip=256 is installed in both the program and every local kernel. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
variable {d N : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

set_option synthInstance.maxSize 1024 in
theorem sourceNativeSampler_recordedHistory (c : ProgramConfig)
    (hab : c.a<c.b) (hN : 0<N) (hm : 0<c.m) (hr : 2*c.r^2≤c.m) (heta : c.eta≤1)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (J q : ℕ) (pad : Draw J (RetainedVisitData d)) :
    let c':=sourceProgramConfig c
    let B:=c'.nativeSelector (N:=N) (J:=J) (q:=q) score
    let R:=c'.nativeRecorder (N:=N) (J:=J) score
    let S:=seededReadout (probeLaw (ι:=Fin d) q) B (c'.nativeSelector_measurable hab hN score hs)
    let P:=seededReadout (nativeNodalLaw d) R (c'.nativeRecorder_measurable score hs)
    let Q:=fun k : Addr N J => (c'.readyAt (d:=d) hm hr k).paidKernel c'.order score c'.eta
      (c'.localRadius (c'.stepAt N k.2)) (c'.stepAt N k.2) (c'.stepAt_pos hab hN k.2).le
    let : ∀ k,IsMarkovKernel (Q k):=fun k => (c'.readyAt hm hr k).paidKernel_isMarkov c'.order
      score hs c'.eta (c'.localRadius (c'.stepAt N k.2)) (c'.stepAt N k.2) (c'.stepAt_pos hab hN k.2).le
    (sourceNativeSampler c d N J q hab hN hm hr).outputLaw score=
      (implLaw S P pad Q (stdGaussian X) (c.cap N J)).map (c.nativeReadout ∘ stateAt (c.cap N J)) := by
  intro c' B R S P Q hQ
  exact (c'.nativeSamplerRight_output_law_eq d N J q hab hN hm hr heta score).trans
    (c'.nativeSampler_outputLaw_eq_recordedHistory hab hN hm hr score hs J q pad)

end SqrtDiffusion.CurrentUpper
