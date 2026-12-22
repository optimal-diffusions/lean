import SqrtDiffusion.CurrentUpper.SourceRawRecording
import SqrtDiffusion.CurrentUpper.RetainedConsistency

/-! A finite source recording packs into the common retained-history space,
keeping every raw decision and endpoint while dropping the redundant level. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Finset Preorder
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
universe u
variable {N J : ℕ} {Z U : Type u} [MeasurableSpace Z] [MeasurableSpace U]

def sourceRetainRecorded (pad : U×State N Z) : (n : ℕ) → History N J Z U n → RetainedHistory (State N Z) U
  | 0,h => retainedStart pad (recordedBase 0 h)
  | n+1,h =>
    let old:=sourceRetainRecorded pad n (frestrictLe₂ (Nat.le_succ n) h)
    let last:=recordedDraws (n+1) h ⟨n,Nat.lt_succ_self n⟩
    retainedPush ((old,last.1.2),last.2)

theorem measurable_sourceRetainRecorded (pad : U×State N Z) (n : ℕ) :
    Measurable (sourceRetainRecorded (J:=J) pad n):=by
  induction n with
  | zero => exact (measurable_retainedStart pad).comp (measurable_recordedBase 0)
  | succ n ih =>
    have hold:=ih.comp (measurable_frestrictLe₂ (Nat.le_succ n))
    have hlast : Measurable (fun h : History N J Z U (n+1) => recordedDraws (n+1) h ⟨n,Nat.lt_succ_self n⟩):=
      (measurable_pi_apply ⟨n,Nat.lt_succ_self n⟩).comp (measurable_recordedDraws (n+1))
    exact measurable_retainedPush.comp ((hold.prodMk hlast.fst.snd).prodMk hlast.snd)

omit [MeasurableSpace Z] [MeasurableSpace U] in
@[simp] theorem sourceRetainRecorded_current (pad : U×State N Z) (n : ℕ) (h : History N J Z U n) :
    retainedCurrent (sourceRetainRecorded pad n h)=stateAt n h:=by
  cases n <;> rfl

omit [MeasurableSpace Z] [MeasurableSpace U] in
@[simp] theorem sourceRetainRecorded_length (pad : U×State N Z) (n : ℕ) (h : History N J Z U n) :
    retainedLength (sourceRetainRecorded pad n h)=n:=by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun i => i+1) (ih _)

@[simp] theorem sourceRetainRecorded_zero (pad : U×State N Z) (x : State N Z) :
    sourceRetainRecorded (J:=J) pad 0 (initialRecorded x)=retainedStart pad x:=rfl

@[simp] theorem sourceRetainRecorded_append (pad : U×State N Z) (n : ℕ)
    (h : History N J Z U n) (a : Draw J U) (y : State N Z) :
    sourceRetainRecorded pad (n+1) (recordedAppend n (h,(a,y)))=
      retainedPush ((sourceRetainRecorded pad n h,a.2),y):=by
  have hl : recordedDraws (n+1) (recordedAppend n (h,(a,y))) ⟨n,Nat.lt_succ_self n⟩=(a,y):=
    recordedAppend_last n (h,(a,y))
  simp only [sourceRetainRecorded,recordedAppend_restrict,hl]

end SqrtDiffusion.CurrentUpper
