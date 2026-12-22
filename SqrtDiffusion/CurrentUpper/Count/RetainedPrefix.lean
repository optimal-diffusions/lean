import SqrtDiffusion.CurrentUpper.SourcePackedLaw
import SqrtDiffusion.CurrentUpper.SourceRetainGood
import SqrtDiffusion.CurrentUpper.RetainedJointRow
import SqrtDiffusion.CurrentUpper.RetainedHistoryMeasure

/-! Reading a fixed prefix state of a full retained history preserves its actual earlier state law. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper.Count
open MeasureTheory ProbabilityTheory Set Preorder
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
universe u
variable {N J : ℕ} {Z U : Type u} [MeasurableSpace Z] [MeasurableSpace U]

omit [MeasurableSpace Z] [MeasurableSpace U] in
theorem retainedIncoming_sourceRetainRecorded (pad : U×State N Z) (n : ℕ)
    (h : History N J Z U n) {k : ℕ} (hk : k≤n) :
    retainedIncoming (sourceRetainRecorded pad n h) k=stateAt k (frestrictLe₂ hk h) := by
  induction n generalizing k with
  | zero =>
    have he : k=0:=by omega
    subst k
    rfl
  | succ n ih =>
    by_cases he : k=n+1
    · subst k
      have hc:=sourceRetainRecorded_consistent pad (n+1) h
      rw [RetainedConsistent,sourceRetainRecorded_length,sourceRetainRecorded_current] at hc
      exact hc
    · have hkn : k≤n:=by omega
      change retainedIncoming (retainedPush
        ((sourceRetainRecorded pad n (frestrictLe₂ (Nat.le_succ n) h),
          (recordedDraws (n+1) h ⟨n,Nat.lt_succ_self n⟩).1.2),
          (recordedDraws (n+1) h ⟨n,Nat.lt_succ_self n⟩).2)) k=_
      rw [retainedPush_incoming_old _ (by rw [sourceRetainRecorded_length]; exact hkn)]
      exact ih _ hkn

/-- Generic retained history iteration, before any endpoint-family specialization. -/
def retainedPrefixLaw (D : Kernel (State N Z) U) [IsMarkovKernel D]
    (A : Kernel (State N Z×U) (State N Z)) [IsMarkovKernel A]
    (pad : U×State N Z) (mu : Measure (State N Z)) (n : ℕ) :=
  (mu.map (retainedStart pad)).bind
    (decisionKernel (retainedDecision D) (retainedCompletion A)^n)

def prefixJoint (D : Kernel (State N Z) U) (A : Kernel (State N Z×U) (State N Z)) :
    Kernel (State N Z) (Draw 0 U×State N Z):=
  (D ⊗ₖ A).map (fun p => ((0,p.1),p.2))
instance (D : Kernel (State N Z) U) [IsMarkovKernel D]
    (A : Kernel (State N Z×U) (State N Z)) [IsMarkovKernel A] : IsMarkovKernel (prefixJoint D A):=
  Kernel.IsMarkovKernel.map _ ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

theorem prefixJoint_step (D : Kernel (State N Z) U) [IsMarkovKernel D]
    (A : Kernel (State N Z×U) (State N Z)) [IsMarkovKernel A] :
    sourcePackedStep (prefixJoint D A)=decisionKernel (retainedDecision D) (retainedCompletion A) := by
  apply sourcePackedStep_eq_retained
  unfold prefixJoint
  rw [←Kernel.map_comp_right _ ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    (measurable_fst.snd.prodMk measurable_snd)]
  exact Kernel.map_id _

theorem retainedPrefixLaw_map_incoming (D : Kernel (State N Z) U) [IsMarkovKernel D]
    (A : Kernel (State N Z×U) (State N Z)) [IsMarkovKernel A]
    (pad : U×State N Z) (mu : Measure (State N Z)) [IsProbabilityMeasure mu]
    {k n : ℕ} (hk : k≤n) :
    (retainedPrefixLaw D A pad mu n).map (fun h => retainedIncoming h k)=
      mu.bind (decisionKernel D A^k) := by
  let K:=prefixJoint D A
  let H:=finiteHistoryLaw (mu.map initialRecorded) (sourceRecordedJoint K) n
  have hPack : H.map (sourceRetainRecorded pad n)=retainedPrefixLaw D A pad mu n := by
    rw [sourcePackedLaw,prefixJoint_step]
    rfl
  have hm : Measurable (fun h : History N 0 Z U n => retainedIncoming (sourceRetainRecorded pad n h) k):=
    (measurable_retainedIncoming k).comp (measurable_sourceRetainRecorded pad n)
  have hEq : (fun h : History N 0 Z U n => retainedIncoming (sourceRetainRecorded pad n h) k)=
      (stateAt k) ∘ frestrictLe₂ hk :=funext (fun h => retainedIncoming_sourceRetainRecorded pad n h hk)
  rw [←hPack,Measure.map_map (measurable_retainedIncoming k) (measurable_sourceRetainRecorded pad n)]
  change H.map (fun h => retainedIncoming (sourceRetainRecorded pad n h) k)=_
  rw [hEq,
    ←Measure.map_map (measurable_stateAt k) (measurable_frestrictLe₂ hk),finiteHistoryLaw_map_frestrictLe₂]
  have hPackK:=sourcePackedLaw mu K pad k
  have hCurrent:=retainedHistoryMeasure_readout mu D A pad k id measurable_id
  rw [Measure.map_id] at hCurrent
  rw [←prefixJoint_step,←hPackK,Function.id_comp,
    Measure.map_map measurable_retainedCurrent (measurable_sourceRetainRecorded pad k)] at hCurrent
  simpa only [Function.comp_def,sourceRetainRecorded_current] using hCurrent

end SqrtDiffusion.CurrentUpper.Count
