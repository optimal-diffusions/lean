import SqrtDiffusion.CurrentUpper.RetainedStatedHistory

/-! Chronological histories retain the actual incoming state at every
record. The consistency check is preserved pointwise by every endpoint. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory
variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

def RetainedConsistent (h : RetainedHistory X U) : Prop:=retainedIncoming h (retainedLength h)=retainedCurrent h

omit [MeasurableSpace X] [MeasurableSpace U] in
theorem retainedStart_consistent (pad : U×X) (x : X) : RetainedConsistent (retainedStart pad x):=rfl

omit [MeasurableSpace X] [MeasurableSpace U] in
theorem retainedPush_record_old (v : (RetainedHistory X U × U) × X) {i : ℕ}
    (hi : i<retainedLength v.1.1) : retainedRecords (retainedPush v) i=retainedRecords v.1.1 i:=by
  unfold retainedRecords retainedPush retainedLength at *
  exact Function.update_of_ne (Nat.ne_of_lt hi) _ _

omit [MeasurableSpace X] [MeasurableSpace U] in
theorem retainedPush_incoming_old (v : (RetainedHistory X U × U) × X) {i : ℕ}
    (hi : i≤retainedLength v.1.1) : retainedIncoming (retainedPush v) i=retainedIncoming v.1.1 i:=by
  unfold retainedIncoming
  by_cases h0 : i=0
  · simp only [h0,ite_true,retainedPush_initial]
  · simp only [h0,ite_false]
    rw [retainedPush_record_old v (show i-1<retainedLength v.1.1 by omega)]

omit [MeasurableSpace X] [MeasurableSpace U] in
theorem retainedPush_consistent (v : (RetainedHistory X U × U) × X) : RetainedConsistent (retainedPush v):=by
  unfold RetainedConsistent retainedIncoming
  rw [retainedPush_length]
  simp only [Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,ite_false,Nat.add_sub_cancel,
    retainedPush_last,retainedPush_current]

end SqrtDiffusion.CurrentUpper
