import SqrtDiffusion.CurrentUpper.SourceNativeFiniteRowLaw
import SqrtDiffusion.CurrentUpper.SourceAugmentedStateLaw

/-! Exact one-row and capped-output laws of the original raw sampler on the
augmented decisions used for the source history comparison. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.NovemberGridPadding.SinglePath
variable {d N J q : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

theorem sourceNativeStateKernel_eq_augmented (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (hm : 0<c.m) (hr : 2*c.r^2≤c.m) (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    sourceNativeStateKernel (N:=N) (J:=J) (q:=q) c hab hN hm hr score hs=
      decisionKernel (SourceAugmented.decision (d:=d) (N:=N) (J:=J) (q:=q) c)
        (SourceAugmented.completion c hab hN score hs (sourceFiniteAddressKernel c hab hN hm hr score hs)) := by
  exact (sourceNativeStateKernel_eq_finite c hab hN hm hr score hs).trans
    (sourceAugmentedStateKernel_eq_recorded (q:=q) c hab hN score hs
      (sourceFiniteAddressKernel c hab hN hm hr score hs)).symm

theorem sourceNativeSampler_augmented_outputLaw (c : ProgramConfig)
    (hab : c.a<c.b) (hN : 0<N) (hm : 0<c.m) (hr : 2*c.r^2≤c.m)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    (sourceNativeSampler c d N J q hab hN hm hr).outputLaw score=
      (((stdGaussian X).map (startTag (N:=N))).bind
        (decisionKernel (SourceAugmented.decision (d:=d) (N:=N) (J:=J) (q:=q) c)
          (SourceAugmented.completion c hab hN score hs (sourceFiniteAddressKernel c hab hN hm hr score hs)) ^ c.cap N J)).map
            c.nativeReadout := by
  rw [sourceNativeSampler_exact_outputLaw,sourceNativeStateKernel_eq_augmented]

end SqrtDiffusion.CurrentUpper
