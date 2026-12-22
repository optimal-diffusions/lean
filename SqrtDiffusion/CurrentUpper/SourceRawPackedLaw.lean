import SqrtDiffusion.CurrentUpper.SourceRawExactJoint
import SqrtDiffusion.CurrentUpper.SourceAugmentedHistory

/-! Exact all-array recording and the actual augmented history use one
common law, before any bad-event test or deterministic output projection. -/
noncomputable section
set_option synthInstance.maxSize 2048
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.NovemberGridPadding.SinglePath
variable {d N J q : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

theorem sourceRaw_packed_step (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (E : Addr N J → Kernel X X) [∀ k,IsMarkovKernel (E k)] :
    sourcePackedStep (sourceRawExactJoint (q:=q) c hab hN score hs E)=
      decisionKernel (retainedDecision (SourceAugmented.decision c))
        (retainedCompletion (SourceAugmented.completion c hab hN score hs (sourceExactFamily c E))):=
  sourcePackedStep_eq_retained _ _ _ (sourceRawExactJoint_map c hab hN score hs E)

set_option maxHeartbeats 400000 in
theorem sourceRaw_exactLaw_packed (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (E : Addr N J → Kernel X X) [∀ k,IsMarkovKernel (E k)]
    (mu : Measure X) [IsProbabilityMeasure mu] (n : ℕ) :
    let row:=sourceRawRecording (N:=N) (J:=J) (q:=q) (NP:=c.Jp*c.m) c hab hN score hs
    (exactLaw row.fst row.condKernel 0 E mu n).map (sourceRetainRecorded 0 n)=
      sourceAugmentedHistoryLaw (q:=q) c hab hN score hs (sourceExactFamily c E)
        (mu.map (startTag (N:=N))) n:=by
  intro row
  have H:=sourcePacked_exactLaw row.fst row.condKernel 0 E mu 0 n
  change (exactLaw row.fst row.condKernel 0 E mu n).map (sourceRetainRecorded 0 n)=
    ((mu.map (startTag (N:=N))).map (retainedStart 0)).bind
      (sourcePackedStep (sourceRawExactJoint c hab hN score hs E)^n) at H
  rw [sourceRaw_packed_step] at H
  exact H

end SqrtDiffusion.CurrentUpper
