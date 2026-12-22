import SqrtDiffusion.CurrentUpper.SourceAugmentedCompletionLaw
import SqrtDiffusion.CurrentUpper.SourceFiniteDecisionLaw
import SqrtDiffusion.CurrentUpper.GoodPrefixKernel

/-! The augmented row, with all candidate arrays retained before the test,
projects to the same selected finite-record state kernel. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.NovemberGridPadding.SinglePath SqrtDiffusion.NovemberGridPadding.GaussianSelector
variable {d N J q : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

def sourceRecordedStateKernel (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (Q : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) : Kernel (State N X) (State N X):=
  ((paddedRecording
    (seededReadout (probeLaw (ι:=Fin d) q) (c.nativeSelector score) (c.nativeSelector_measurable hab hN score hs))
    (sourceFiniteRecording c score hs) (0 : Draw J (SourceGridData d (c.Jp*c.m)))) ⊗ₖ
    paddedCompletion (implementedLookup Q)).map Prod.snd

theorem sourceAugmentedStateKernel_eq_recorded (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (Q : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) [∀ k,IsMarkovKernel (Q k)] :
    decisionKernel (SourceAugmented.decision (d:=d) (N:=N) (J:=J) (q:=q) c)
      (SourceAugmented.completion c hab hN score hs Q)=sourceRecordedStateKernel (q:=q) c hab hN score hs Q := by
  classical
  let S:=seededReadout (probeLaw (ι:=Fin d) q) (c.nativeSelector (N:=N) (J:=J) score)
    (c.nativeSelector_measurable hab hN score hs)
  let P:=sourceFiniteRecording (N:=N) (J:=J) (NP:=c.Jp*c.m) c score hs
  let L:=paddedRecording S P (0 : Draw J (SourceGridData d (c.Jp*c.m)))
  let C:=paddedCompletion (implementedLookup Q)
  apply Kernel.ext
  intro x
  apply Measure.ext_of_lintegral
  intro g hg
  change (∫⁻ y,g y ∂((SourceAugmented.decision c ⊗ₖ SourceAugmented.completion c hab hN score hs Q).map Prod.snd) x)=
    ∫⁻ y,g y ∂((L ⊗ₖ C).map Prod.snd) x
  rw [Kernel.lintegral_map _ measurable_snd _ hg,Kernel.lintegral_map _ measurable_snd _ hg]
  have hl:=Kernel.lintegral_compProd (SourceAugmented.decision (d:=d) (N:=N) (J:=J) (q:=q) c)
    (SourceAugmented.completion c hab hN score hs Q) x
    (f:=fun p : SourceAugmented.Raw (d:=d) (J:=J) (q:=q) c × State N X => g p.2) (hg.comp measurable_snd)
  have hr:=Kernel.lintegral_compProd L C x
    (f:=fun p : Draw J (SourceGridData d (c.Jp*c.m)) × State N X => g p.2) (hg.comp measurable_snd)
  rw [hl,hr]
  by_cases hx : x.1.val<N
  · have hD : SourceAugmented.decision (d:=d) (J:=J) (q:=q) c x=sourceAugmentedNoiseLaw d J q (c.Jp*c.m):=by
      unfold SourceAugmented.decision
      rw [Kernel.piecewise_apply,ite_eq_left (show x∈SourceAugmented.live from hx)]
      rfl
    have hL : L x=(sourceAugmentedNoiseLaw d J q (c.Jp*c.m)).map (fun w => sourceGridDraw c score (x,w)):=
      (paddedRecording_active S P _ x hx).trans (sourceCandidateDraw_row c hab hN score hs x).symm
    have hm : Measurable (fun w : SourceAugmentedNoise d J q (c.Jp*c.m) => sourceGridDraw c score (x,w)):=
      (measurable_sourceGridDraw c hab hN score hs).comp measurable_prodMk_left
    have hC : Measurable (fun a : Draw J (SourceGridData d (c.Jp*c.m)) => ∫⁻ y,g y ∂C (x,a)):=
      (hg.lintegral_kernel (κ:=C)).comp measurable_prodMk_left
    rw [hD,hL,lintegral_map hC hm]
    apply lintegral_congr
    intro w
    rw [SourceAugmented.completion_eq_paddedLookup]
  · have hd : ∀ w : SourceAugmentedNoise d J q (c.Jp*c.m),
        SourceAugmented.completion c hab hN score hs Q (x,w)=Measure.dirac x:=
      fun w => SourceAugmented.completion_terminal c hab hN score hs Q (x,w) hx
    have hc : ∀ a : Draw J (SourceGridData d (c.Jp*c.m)),C (x,a)=Measure.dirac x:=
      fun a => paddedCompletion_inactive _ _ hx
    simp_rw [hd,hc,lintegral_dirac' _ hg]
    simp only [lintegral_const,measure_univ,mul_one]

end SqrtDiffusion.CurrentUpper
