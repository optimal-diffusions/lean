import SqrtDiffusion.CurrentUpper.SourcePackedRecovery
import SqrtDiffusion.CurrentUpper.SourceRawDecisionSupport
import SqrtDiffusion.Probability.AdaptiveHellingerSharedRecording

/-! Every actual raw recording satisfies the recoverable selector relation,
under either endpoint law and without any support restriction on the prior. -/
noncomputable section
set_option synthInstance.maxSize 2048
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Finset Preorder
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
variable {d N J q : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

def sourceSelectedAt (c : ProgramConfig) (score : ℝ → X → X) (i : ℕ)
    (p : History N J X (SourceAugmentedNoise d J q (c.Jp*c.m)) i×Draw J (SourceAugmentedNoise d J q (c.Jp*c.m))) : Prop:=
  p.2.1=c.nativeSelector score (stateAt i p.1,p.2.2.1)

theorem sourceSelectedAt_measurable (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) (i : ℕ) :
    MeasurableSet {p | sourceSelectedAt (N:=N) (J:=J) (q:=q) c score i p}:=
  measurableSet_eq_fun measurable_snd.fst
    ((c.nativeSelector_measurable hab hN score hs).comp
      (((measurable_stateAt i).comp measurable_fst).prodMk measurable_snd.snd.fst))

theorem sourceRawRecording_level_ae (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) (x : State N X) :
    let row:=sourceRawRecording (N:=N) (J:=J) (q:=q) (NP:=c.Jp*c.m) c hab hN score hs
    ∀ᵐa ∂paddedRecording row.fst row.condKernel 0 x,a.1=c.nativeSelector score (x,a.2.1):=by
  intro row
  by_cases hx : x.1.val<N
  · filter_upwards [sourceRawRecording_selector_ae (J:=J) (q:=q) c hab hN score hs x hx] with a ha
    exact congrArg Prod.fst ha
  · rw [paddedRecording_inactive _ _ _ _ hx]
    rw [ae_dirac_eq]
    change (0 : Level J)=c.nativeSelector score (x,(0 : Fin q → X))
    simp only [ProgramConfig.nativeSelector,fixedSelector,dite_eq_right hx]

set_option maxHeartbeats 400000 in
theorem sourceRecording_selected_ae (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (mu : Measure (State N X)) [IsProbabilityMeasure mu]
    (C : (i : ℕ) → Kernel
      (History N J X (SourceAugmentedNoise d J q (c.Jp*c.m)) i×Draw J (SourceAugmentedNoise d J q (c.Jp*c.m))) (State N X))
    [∀i,IsMarkovKernel (C i)] (n : ℕ) :
    let row:=sourceRawRecording (N:=N) (J:=J) (q:=q) (NP:=c.Jp*c.m) c hab hN score hs
    ∀ᵐh ∂sharedRecordingLaw mu (liftedRecording row.fst row.condKernel 0) C n,
      ∀i : Fin n,(recordedDraws n h i).1.1=
        c.nativeSelector score (stateAt i.val (frestrictLe₂ i.isLt.le h),(recordedDraws n h i).1.2.1):=by
  intro row
  let S:=liftedRecording row.fst row.condKernel 0
  have H (i : Fin n) : ∀ᵐh ∂sharedRecordingLaw mu S C n,
      sourceSelectedAt c score i.val (recordedAugmentation i.val n i.isLt h):=by
    have hp:=sourceSelectedAt_measurable (J:=J) (q:=q) c hab hN score hs i.val
    apply (ae_map_iff (measurable_recordedAugmentation i.val n i.isLt).aemeasurable hp).1
    rw [sharedRecordingLaw_map_recordedAugmentation mu S C i.val n i.isLt]
    apply (Measure.ae_compProd_iff hp).2
    exact .of_forall fun h => sourceRawRecording_level_ae c hab hN score hs (stateAt i.val h)
  filter_upwards [ae_all_iff.mpr H] with h hh
  intro i
  exact hh i

end SqrtDiffusion.CurrentUpper
