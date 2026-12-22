import SqrtDiffusion.CurrentUpper.SourceRawAuxiliaryFamily
import SqrtDiffusion.CurrentUpper.SourceRawJoint
import SqrtDiffusion.CurrentUpper.SourceRawPackedLaw

/-! The auxiliary law on raw finite recordings packs to the identical
augmented history used in the literal native comparison. -/
noncomputable section
set_option synthInstance.maxSize 2048
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.NovemberGridPadding.SinglePath
variable {d N J q : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

def sourceRawAuxiliaryJoint (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (B : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) :
    Kernel (State N X) (Draw J (SourceAugmentedNoise d J q (c.Jp*c.m))×State N X):=
  let row:=sourceRawRecording (q:=q) (NP:=c.Jp*c.m) c hab hN score hs
  paddedRecording row.fst row.condKernel 0 ⊗ₖ
    paddedCompletion (implementedLookup (sourceRawAuxiliaryFamily c score hs B))

instance (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (B : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) [∀k,IsMarkovKernel (B k)] :
    IsMarkovKernel (sourceRawAuxiliaryJoint (q:=q) c hab hN score hs B):=by
  unfold sourceRawAuxiliaryJoint
  infer_instance

theorem sourceRawAuxiliary_packed_step (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (B : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) [∀k,IsMarkovKernel (B k)] :
    sourcePackedStep (sourceRawAuxiliaryJoint (q:=q) c hab hN score hs B)=
      decisionKernel (retainedDecision (SourceAugmented.decision c))
        (retainedCompletion (SourceAugmented.completion c hab hN score hs B)):=by
  apply sourcePackedStep_eq_retained
  exact sourceRawJoint_map c hab hN score hs _ _ (sourceAuxiliary_augmentedCompletion c hab hN score hs B)
    (fun x hx => paddedCompletion_inactive _ _ hx)
    (fun x hx => SourceAugmented.completion_terminal c hab hN score hs B (x,0) hx)

set_option maxHeartbeats 400000 in
theorem sourceRaw_implLaw_packed (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (B : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) [∀k,IsMarkovKernel (B k)]
    (mu : Measure X) [IsProbabilityMeasure mu] (n : ℕ) :
    let row:=sourceRawRecording (N:=N) (J:=J) (q:=q) (NP:=c.Jp*c.m) c hab hN score hs
    (implLaw row.fst row.condKernel 0 (sourceRawAuxiliaryFamily c score hs B) mu n).map
      (sourceRetainRecorded 0 n)=
      sourceAugmentedHistoryLaw (q:=q) c hab hN score hs B (mu.map (startTag (N:=N))) n:=by
  intro row
  have he : (fun i => liftedRecording row.fst row.condKernel 0 i ⊗ₖ
      implComplete (sourceRawAuxiliaryFamily c score hs B) i)=
      sourceRecordedJoint (sourceRawAuxiliaryJoint c hab hN score hs B):=by
    funext i
    exact (sourceRecordedJoint_compProd row.fst row.condKernel 0 _ i).symm
  unfold implLaw sharedRecordingLaw
  rw [he,sourcePackedLaw,sourceRawAuxiliary_packed_step]
  rfl

end SqrtDiffusion.CurrentUpper
