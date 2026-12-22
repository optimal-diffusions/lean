import SqrtDiffusion.CurrentUpper.SourcePackedStep

/-! Packing the complete finite source recording gives exactly the
homogeneous iteration of the retained joint-row transition. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
universe u
variable {N J : ℕ} {Z U : Type u} [MeasurableSpace Z] [MeasurableSpace U]

def sourceRecordedJoint (K : Kernel (State N Z) (Draw J U×State N Z)) (n : ℕ) :
    Kernel (History N J Z U n) (Draw J U×State N Z):=
  K.comap (stateAt n) (measurable_stateAt n)

instance (K : Kernel (State N Z) (Draw J U×State N Z)) [IsMarkovKernel K] (n : ℕ) :
    IsMarkovKernel (sourceRecordedJoint K n):=by unfold sourceRecordedJoint; infer_instance

set_option maxHeartbeats 400000 in
theorem sourcePackedLaw (mu : Measure (State N Z)) [IsProbabilityMeasure mu]
    (K : Kernel (State N Z) (Draw J U×State N Z)) [IsMarkovKernel K] (pad : U×State N Z) (n : ℕ) :
    (finiteHistoryLaw (mu.map initialRecorded) (sourceRecordedJoint K) n).map
      (sourceRetainRecorded pad n)=
      (mu.map (retainedStart pad)).bind (sourcePackedStep K ^ n):=by
  induction n with
  | zero =>
    rw [finiteHistoryLaw_zero,Measure.map_map (measurable_sourceRetainRecorded pad 0) initialRecorded.measurable]
    change mu.map (fun x => retainedStart pad x)=(mu.map (retainedStart pad)).bind (fun h => Measure.dirac h)
    exact Measure.bind_dirac.symm
  | succ n ih =>
    have he:=congrArg (fun nu : Measure (History N J Z U n×(Draw J U×State N Z)) => nu.map (recordedAppend n))
      (finiteHistoryLaw_recorded_next mu (sourceRecordedJoint K) n)
    rw [Measure.map_map (recordedAppend n).measurable (recordedAppend n).symm.measurable] at he
    have hc : (recordedAppend (H:=State N Z) (E:=Draw J U×State N Z) n) ∘ (recordedAppend n).symm=id:=
      (recordedAppend n).self_comp_symm
    rw [hc,Measure.map_id] at he
    rw [he,sourceRecordedJoint,sourceRetainRecorded_next_map,ih,pow_succ']
    change sourcePackedStep K ∘ₘ ((sourcePackedStep K ^ n) ∘ₘ (mu.map (retainedStart pad)))=
      (sourcePackedStep K ∘ₖ (sourcePackedStep K ^ n)) ∘ₘ (mu.map (retainedStart pad))
    exact Measure.comp_assoc

end SqrtDiffusion.CurrentUpper
