import SqrtDiffusion.CurrentUpper.SourcePackedLaw

/-! The repository's finite exact recording and the homogeneous packed
joint-row iteration retain exactly the same complete history. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
universe u
variable {N J : ℕ} {Z U : Type u} [MeasurableSpace Z] [MeasurableSpace U]

set_option maxHeartbeats 400000 in
theorem sourceRecordedJoint_compProd (S : Kernel (State N Z) (Level J))
    (P : Kernel (State N Z×Level J) U) [IsMarkovKernel S] [IsMarkovKernel P]
    (dummy : Draw J U) (E : Kernel (Input N J Z U) Z) [IsMarkovKernel E] (n : ℕ) :
    sourceRecordedJoint (paddedRecording S P dummy ⊗ₖ paddedCompletion E) n=
      liftedRecording S P dummy n ⊗ₖ liftedCompletion E n:=by
  apply Kernel.ext
  intro h
  apply Measure.ext_of_lintegral
  intro f hf
  change (∫⁻ y,f y ∂(paddedRecording S P dummy ⊗ₖ paddedCompletion E) (stateAt n h))=_
  rw [Kernel.lintegral_compProd _ _ _ hf,Kernel.lintegral_compProd _ _ _ hf]
  rfl

theorem sourcePacked_exactLaw [MeasurableSpace.CountablyGenerated Z] [MeasurableSpace.CountablyGenerated U]
    (S : Kernel (State N Z) (Level J)) (P : Kernel (State N Z×Level J) U)
    [IsMarkovKernel S] [IsMarkovKernel P] (dummy : Draw J U)
    (E : Addr N J → Kernel Z Z) [∀ a,IsMarkovKernel (E a)]
    (mu : Measure Z) [IsProbabilityMeasure mu] (pad : U×State N Z) (n : ℕ) :
    (exactLaw S P dummy E mu n).map (sourceRetainRecorded pad n)=
      ((mu.map (startTag (N:=N))).map (retainedStart pad)).bind
        (sourcePackedStep (paddedRecording S P dummy ⊗ₖ paddedCompletion (exactLookup (Ω:=U) E)) ^ n):=by
  have he : (fun i => liftedRecording S P dummy i ⊗ₖ exactComplete E i)=
      sourceRecordedJoint (paddedRecording S P dummy ⊗ₖ paddedCompletion (exactLookup (Ω:=U) E)):=by
    funext i
    exact (sourceRecordedJoint_compProd S P dummy _ i).symm
  unfold exactLaw sharedRecordingLaw
  rw [he]
  exact sourcePackedLaw _ _ pad n

end SqrtDiffusion.CurrentUpper
