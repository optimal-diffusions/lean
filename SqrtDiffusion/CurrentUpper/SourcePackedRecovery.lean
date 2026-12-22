import SqrtDiffusion.CurrentUpper.SourceRetainRecorded
import SqrtDiffusion.CurrentUpper.SourceRawRecording

/-! The omitted selected-level metadata can be recovered from the retained
incoming state and raw selector bank. All raw arrays and endpoints are literal. -/
noncomputable section
set_option synthInstance.maxSize 2048
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Finset Preorder
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
universe u
variable {N J : ℕ} {Z U : Type u} [MeasurableSpace Z] [MeasurableSpace U]

omit [MeasurableSpace Z] [MeasurableSpace U] in
@[simp] theorem sourceRetainRecorded_initial (pad : U×State N Z) (n : ℕ) (h : History N J Z U n) :
    retainedInitial (sourceRetainRecorded pad n h)=recordedBase n h:=by
  induction n with
  | zero => rfl
  | succ n ih => exact ih _

omit [MeasurableSpace Z] [MeasurableSpace U] in
theorem sourceRetainRecorded_record (pad : U×State N Z) (n : ℕ) (h : History N J Z U n)
    (i : ℕ) (hi : i<n) :
    retainedRecords (sourceRetainRecorded pad n h) i=
      ((recordedDraws n h ⟨i,hi⟩).1.2,(recordedDraws n h ⟨i,hi⟩).2):=by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hlt : i<n
    · change retainedRecords (retainedPush _) i=_
      rw [retainedPush_record_old _ (by rw [sourceRetainRecorded_length]; exact hlt),ih _ hlt]
      rfl
    · have he : i=n:=by omega
      subst i
      change retainedRecords (retainedPush _) n=_
      have hl:=retainedPush_last
        (((sourceRetainRecorded pad n (frestrictLe₂ (Nat.le_succ n) h)),
          (recordedDraws (n+1) h ⟨n,Nat.lt_succ_self n⟩).1.2),
          (recordedDraws (n+1) h ⟨n,Nat.lt_succ_self n⟩).2)
      rwa [sourceRetainRecorded_length] at hl

omit [MeasurableSpace Z] [MeasurableSpace U] in
theorem sourceRetainRecorded_incoming (pad : U×State N Z) (n : ℕ) (h : History N J Z U n)
    (i : ℕ) (hi : i≤n) :
    retainedIncoming (sourceRetainRecorded pad n h) i=stateAt i (frestrictLe₂ hi h):=by
  cases i with
  | zero => exact sourceRetainRecorded_initial pad n h
  | succ i =>
    change (retainedRecords (sourceRetainRecorded pad n h) i).2=_
    rw [sourceRetainRecorded_record pad n h i (by omega)]
    rfl

variable {d q : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

def sourceRecoverRecorded (c : ProgramConfig) (score : ℝ → X → X) (n : ℕ)
    (h : RetainedHistory (State N X) (SourceAugmentedNoise d J q (c.Jp*c.m))) :
    History N J X (SourceAugmentedNoise d J q (c.Jp*c.m)) n:=
  recordedUnflat n (retainedInitial h,fun i =>
    ((c.nativeSelector score (retainedIncoming h i.val,(retainedRecords h i.val).1.1),
      (retainedRecords h i.val).1),(retainedRecords h i.val).2))

theorem measurable_sourceRecoverRecorded (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) (n : ℕ) :
    Measurable (sourceRecoverRecorded (N:=N) (J:=J) (q:=q) c score n):=by
  apply (recordedFlat n).symm.measurable.comp
  apply measurable_retainedInitial.prodMk
  apply Measurable.of_eval
  intro i
  have hr : Measurable (fun h : RetainedHistory (State N X) (SourceAugmentedNoise d J q (c.Jp*c.m)) => retainedRecords h i.val):=
    (measurable_pi_apply i.val).comp measurable_retainedRecords
  have hj:=(c.nativeSelector_measurable (J:=J) hab hN score hs).comp ((measurable_retainedIncoming i.val).prodMk hr.fst.fst)
  exact (hj.prodMk hr.fst).prodMk hr.snd

theorem sourceRecoverRecorded_retain (c : ProgramConfig) (score : ℝ → X → X) (n : ℕ)
    (h : History N J X (SourceAugmentedNoise d J q (c.Jp*c.m)) n)
    (hsel : ∀i : Fin n,(recordedDraws n h i).1.1=
      c.nativeSelector score (stateAt i.val (frestrictLe₂ i.isLt.le h),(recordedDraws n h i).1.2.1)) :
    sourceRecoverRecorded c score n (sourceRetainRecorded 0 n h)=h:=by
  apply (recordedFlat n).injective
  apply Prod.ext
  · exact sourceRetainRecorded_initial 0 n h
  · funext i
    change ((c.nativeSelector score (retainedIncoming (sourceRetainRecorded 0 n h) i.val,
        (retainedRecords (sourceRetainRecorded 0 n h) i.val).1.1),
        (retainedRecords (sourceRetainRecorded 0 n h) i.val).1),
        (retainedRecords (sourceRetainRecorded 0 n h) i.val).2)=recordedDraws n h i
    rw [sourceRetainRecorded_incoming 0 n h i.val i.isLt.le,sourceRetainRecorded_record 0 n h i.val i.isLt]
    exact Prod.ext (Prod.ext (hsel i).symm rfl) rfl

end SqrtDiffusion.CurrentUpper
