import SqrtDiffusion.CurrentUpper.SourcePackedRecovery

/-! The actual incoming state and raw record are unchanged by packing. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Finset Preorder
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
universe u
variable {N J : ℕ} {Z U : Type u} [MeasurableSpace Z] [MeasurableSpace U]

omit [MeasurableSpace Z] [MeasurableSpace U] in
theorem sourceRetainRecorded_input (pad : U×State N Z) (n : ℕ) (h : History N J Z U n)
    (i : Fin n) :
    (retainedIncoming (sourceRetainRecorded pad n h) i.val,
      (retainedRecords (sourceRetainRecorded pad n h) i.val).1)=
      (stateAt i.val (frestrictLe₂ i.isLt.le h),(recordedDraws n h i).1.2):=by
  rw [sourceRetainRecorded_incoming pad n h i.val i.isLt.le,sourceRetainRecorded_record pad n h i.val i.isLt]

end SqrtDiffusion.CurrentUpper
