import SqrtDiffusion.CurrentUpper.RetainedConsistency

/-! The one bad-history event is the complement of all recorded decisions
being good. It is measured on the augmented history, before any projection. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

def RetainedAllGood (good : Set (X×U)) (h : RetainedHistory X U) : Prop:=
  ∀ i : ℕ,i<retainedLength h → (retainedIncoming h i,(retainedRecords h i).1)∈good

theorem retainedAllGood_measurable {good : Set (X×U)} (hg : MeasurableSet good) :
    MeasurableSet {h : RetainedHistory X U | RetainedAllGood good h}:=by
  have hm (i : ℕ) : MeasurableSet {h : RetainedHistory X U |
      i<retainedLength h → (retainedIncoming h i,(retainedRecords h i).1)∈good}:=by
    classical
    have hguard : MeasurableSet {h : RetainedHistory X U | i<retainedLength h}:=
      measurableSet_lt measurable_const measurable_retainedLength
    have hp:=hg.preimage ((measurable_retainedIncoming i).prodMk
      (((measurable_pi_apply i).comp measurable_retainedRecords).fst))
    convert hguard.compl.union hp using 1
    ext h
    simp only [mem_union,mem_compl_iff,mem_ofPred_eq,mem_preimage,Function.comp_def,imp_iff_not_or]
  convert MeasurableSet.iInter hm using 1
  ext h
  simp only [mem_ofPred_eq,mem_iInter,RetainedAllGood]

omit [MeasurableSpace X] [MeasurableSpace U] in
theorem retainedAllGood_start (good : Set (X×U)) (pad : U×X) (x : X) :
    RetainedAllGood good (retainedStart pad x):=by
  intro i hi
  exact False.elim (Nat.not_lt_zero i hi)

omit [MeasurableSpace X] [MeasurableSpace U] in
theorem retainedAllGood_push (good : Set (X×U)) (v : (RetainedHistory X U × U) × X)
    (hc : RetainedConsistent v.1.1) :
    RetainedAllGood good (retainedPush v) ↔
      RetainedAllGood good v.1.1 ∧ (retainedCurrent v.1.1,v.1.2)∈good := by
  constructor
  · intro H
    constructor
    · intro i hi
      have hh:=H i (by rw [retainedPush_length]; omega)
      rw [retainedPush_record_old v hi,retainedPush_incoming_old v hi.le] at hh
      exact hh
    · have hh:=H (retainedLength v.1.1) (by rw [retainedPush_length]; omega)
      rw [retainedPush_last,retainedPush_incoming_old v le_rfl,hc] at hh
      exact hh
  · rintro ⟨H,hg⟩ i hi
    rw [retainedPush_length] at hi
    by_cases hlt : i<retainedLength v.1.1
    · rw [retainedPush_record_old v hlt,retainedPush_incoming_old v hlt.le]
      exact H i hlt
    · have he : i=retainedLength v.1.1:=by omega
      subst i
      rw [retainedPush_last,retainedPush_incoming_old v le_rfl,hc]
      exact hg

end SqrtDiffusion.CurrentUpper
