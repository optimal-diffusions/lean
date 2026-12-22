import SqrtDiffusion.CurrentUpper.SourceRetainRecorded
import SqrtDiffusion.CurrentUpper.RetainedGoodHistory

/-! Pointwise good-history preservation for the actual deterministic-site
recording, including terminal padding. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
universe u
variable {N J : ℕ} {Z U Xi : Type u} [MeasurableSpace Z] [MeasurableSpace U] [MeasurableSpace Xi]

omit [MeasurableSpace Z] [MeasurableSpace U] [MeasurableSpace Xi] in
theorem sourceRetainRecorded_consistent (pad : U×State N Z) (n : ℕ) (h : History N J Z U n) :
    RetainedConsistent (sourceRetainRecorded pad n h):=by
  cases n with
  | zero => exact retainedStart_consistent pad _
  | succ n => exact retainedPush_consistent _

omit [MeasurableSpace Xi] in
theorem sourceRetainRecorded_site_good (D : State N Z×Xi → Draw J U) (dummy : Draw J U)
    (pad : U×State N Z) (v : Sample N Z Xi) (good : Set (State N Z×U)) (n : ℕ)
    (hg : ∀ i<n,(siteIndexedCurrent D dummy v i,
      (siteIndexedDraw D dummy v (siteIndexedRun D dummy v i)).2)∈good) :
    RetainedAllGood good (sourceRetainRecorded pad n (siteIndexedRecorded D dummy v n)):=by
  induction n with
  | zero => exact retainedAllGood_start good pad _
  | succ n ih =>
    rw [siteIndexedRecorded,sourceRetainRecorded_append]
    apply (retainedAllGood_push good _ (sourceRetainRecorded_consistent pad n _)).mpr
    constructor
    · exact ih (fun i hi => hg i (hi.trans (Nat.lt_succ_self n)))
    · rw [sourceRetainRecorded_current,siteIndexed_stateAt]
      exact hg n (Nat.lt_succ_self n)

end SqrtDiffusion.CurrentUpper
