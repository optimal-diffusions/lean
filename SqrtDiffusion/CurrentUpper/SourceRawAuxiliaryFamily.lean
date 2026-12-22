import SqrtDiffusion.CurrentUpper.SourceExactFamily

/-! The same auxiliary endpoint family viewed on full raw predictor data,
with the cache and selected chronological array computed at the incoming state. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.NovemberGridPadding.SinglePath
variable {d N J q : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

def sourceRawAuxiliaryFamily (c : ProgramConfig) (score : ℝ → X → X)
    (hs : Measurable (Function.uncurry score))
    (B : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) (k : Addr N J) :
    Kernel (X×SourceAugmentedNoise d J q (c.Jp*c.m)) X:=
  (B k).comap (fun p => (p.1,SqrtDiffusion.Oracle.normalizedField score (uniformClock c.a c.b k.1) p.1,p.2.2 k.2))
    (measurable_fst.prodMk
      (((SqrtDiffusion.Oracle.measurable_normalizedField hs).comp (measurable_const.prodMk measurable_fst)).prodMk
        ((measurable_pi_apply k.2).comp measurable_snd.snd)))

instance (c : ProgramConfig) (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (B : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) [∀k,IsMarkovKernel (B k)] :
    ∀k,IsMarkovKernel (sourceRawAuxiliaryFamily (q:=q) c score hs B k):=fun _ => by
  unfold sourceRawAuxiliaryFamily
  infer_instance

theorem sourceAuxiliary_augmentedCompletion (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (B : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) [∀k,IsMarkovKernel (B k)]
    (v : State N X×SourceAugmentedNoise d J q (c.Jp*c.m)) :
    SourceAugmented.completion c hab hN score hs B v=
      paddedCompletion (implementedLookup (sourceRawAuxiliaryFamily c score hs B))
        (v.1,sourceRawDraw c score v):=by
  rw [SourceAugmented.completion_eq_paddedLookup]
  by_cases hv : v.1.1.val<N
  · rw [paddedCompletion_active _ _ hv,paddedCompletion_active _ _ hv,implementedLookup_apply,implementedLookup_apply]
    rfl
  · rw [paddedCompletion_inactive _ _ hv,paddedCompletion_inactive _ _ hv]

end SqrtDiffusion.CurrentUpper
