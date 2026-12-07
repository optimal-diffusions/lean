import SqrtDiffusion.Algorithm.DigestionNativeKernelLaw
import SqrtDiffusion.Algorithm.NovemberImplementedSeedStateLaw

/-! The history actually analyzed is the law of the same measured
native counted program, not only some coincidentally similar Markov chain. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector

namespace SqrtDiffusion.Algorithm.Digestion
local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)
variable {d N : ℕ}

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1200000 in
theorem ProgramConfig.nativeSampler_outputLaw_eq_recordedHistory (c : ProgramConfig)
    (hab : c.a < c.b) (hN : 0 < N) (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m)
    (score : ℝ → V[d] → V[d]) (hs : Measurable (Function.uncurry score))
    (J q : ℕ) (pad : Draw J (RetainedVisitData d)) :
    let B := c.nativeSelector (N := N) (J := J) (q := q) score
    let R := c.nativeRecorder (N := N) (J := J) score
    let S := seededReadout (probeLaw (ι := Fin d) q) B (c.nativeSelector_measurable hab hN score hs)
    let P := seededReadout (nativeNodalLaw d) R (c.nativeRecorder_measurable score hs)
    let Q := fun k : Addr N J =>
      (c.readyAt (d := d) hm hr k).paidKernel c.order score c.eta (c.localRadius (c.stepAt N k.2))
        (c.stepAt N k.2) (c.stepAt_pos hab hN k.2).le
    let : ∀ k, IsMarkovKernel (Q k) := fun k =>
      (c.readyAt hm hr k).paidKernel_isMarkov c.order score hs c.eta
        (c.localRadius (c.stepAt N k.2)) (c.stepAt N k.2) (c.stepAt_pos hab hN k.2).le
    (c.nativeCountedSampler d N J q hab hN hm hr).outputLaw score =
      (implLaw S P pad Q (stdGaussian V[d]) (c.cap N J)).map
        (c.nativeReadout ∘ stateAt (c.cap N J)) := by
  intro B R S P Q hQ
  have hκ : c.nativeStateKernel hab hN hm hr score hs J q = implStateKernel S P pad Q := by
    apply Kernel.ext
    intro v
    exact c.nativeStateKernel_is_recordedRound hab hN hm hr score hs J q pad v
  rw [c.nativeSampler_outputLaw_eq_iteratedKernel hab hN hm hr score hs J q,hκ,
    ← implLaw_map_stateAt_eq_bind_pow S P pad Q (stdGaussian V[d]) (c.cap N J),
    Measure.map_map c.nativeReadout_measurable (measurable_stateAt _)]

end SqrtDiffusion.Algorithm.Digestion
