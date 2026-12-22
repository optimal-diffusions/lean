import SqrtDiffusion.CurrentUpper.SourceAugmentedCompletionLaw
import SqrtDiffusion.CurrentUpper.SourceRawRecording

/-! Genuine exact endpoint rows lifted to the same finite predictor-label
space; unused cache/arrays are retained without changing the endpoint law. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.NovemberGridPadding.SinglePath
variable {d N J q : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

def sourceExactFamily (c : ProgramConfig) (E : Addr N J → Kernel X X)
    (k : Addr N J) : Kernel (SourceFiniteLabels d (c.Jp*c.m)) X:=
  (E k).comap Prod.fst measurable_fst

instance (c : ProgramConfig) (E : Addr N J → Kernel X X) [∀ k,IsMarkovKernel (E k)] (k : Addr N J) :
    IsMarkovKernel (sourceExactFamily c E k):=by unfold sourceExactFamily; infer_instance
instance sourceExactFamily_markov (c : ProgramConfig) (E : Addr N J → Kernel X X) [∀ k,IsMarkovKernel (E k)] :
    ∀ k,IsMarkovKernel (sourceExactFamily c E k):=fun _ => inferInstance

theorem sourceExact_augmentedCompletion (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (E : Addr N J → Kernel X X) [∀ k,IsMarkovKernel (E k)]
    (v : State N X×SourceAugmentedNoise d J q (c.Jp*c.m)) :
    SourceAugmented.completion c hab hN score hs (sourceExactFamily c E) v=
      paddedCompletion (exactLookup (Ω:=SourceAugmentedNoise d J q (c.Jp*c.m)) E)
        (v.1,sourceRawDraw c score v):=by
  rw [SourceAugmented.completion_eq_paddedLookup]
  by_cases hv : v.1.1.val<N
  · rw [paddedCompletion_active _ _ hv,paddedCompletion_active _ _ hv,
      implementedLookup_apply,exactLookup_apply]
    rfl
  · rw [paddedCompletion_inactive _ _ hv,paddedCompletion_inactive _ _ hv]

end SqrtDiffusion.CurrentUpper
