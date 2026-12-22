import SqrtDiffusion.CurrentUpper.RetainedHistory

/-! A measurable report may depend on the incoming state and the current
decision. It keeps the original initial state and every actual new endpoint. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory
variable {X U V : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace V]

def retainedIncoming (h : RetainedHistory X U) (i : ℕ) : X:=
  if i=0 then retainedInitial h else (retainedRecords h (i-1)).2

theorem measurable_retainedIncoming (i : ℕ) :
    Measurable (fun h : RetainedHistory X U => retainedIncoming h i):=by
  by_cases hi : i=0
  · simpa only [retainedIncoming,hi,ite_true] using (measurable_retainedInitial (X:=X) (U:=U))
  · simpa only [retainedIncoming,hi,ite_false,Function.comp_def] using
      (((measurable_pi_apply (i-1)).comp (measurable_retainedRecords (X:=X) (U:=U))).snd)

def retainedStatedProjection (report : X×U → V) (n : ℕ) (h : RetainedHistory X U) :
    X × (Fin n → V×X):=
  (retainedInitial h,fun i => (report (retainedIncoming h i.val,(retainedRecords h i.val).1),(retainedRecords h i.val).2))

theorem measurable_retainedStatedProjection (report : X×U → V) (hr : Measurable report) (n : ℕ) :
    Measurable (retainedStatedProjection report n):=by
  apply measurable_retainedInitial.prodMk
  apply Measurable.of_eval
  intro i
  have hp : Measurable (fun h : RetainedHistory X U => retainedRecords h i.val):=
    (measurable_pi_apply i.val).comp measurable_retainedRecords
  exact (hr.comp ((measurable_retainedIncoming i.val).prodMk hp.fst)).prodMk hp.snd

end SqrtDiffusion.CurrentUpper
