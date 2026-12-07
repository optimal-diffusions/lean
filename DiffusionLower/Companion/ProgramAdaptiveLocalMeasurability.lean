import DiffusionLower.Companion.ProgramKLCoarseMeasurability
import DiffusionLower.Companion.ProgramCorrectorMeasurability
import DiffusionLower.Companion.SeededAdaptiveProgram

/-! # Actual item-wise adaptive program families and natural pending memory

The item is fixed before dependent local dimensions are instantiated. The
seed conversion is proved from all four literal projections. Pending memory
retains its complete cache and stored array, including the none branch.
Exact global contract independently reviewed by sec6_branch_audit and
released by root; no field, prior, law or reached-state premise occurs.
-/
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024
open MeasureTheory
open scoped Classical
namespace DiffusionLower.Companion.ProgramMeasurability
open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Algorithm
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.V3Sampler
open SqrtDiffusion.Algorithm.V3ClaimAWire SqrtDiffusion.Algorithm.DirectApprox
open PredictorRecords KLResultRecords CachedLocalProgram ObservableControl SeededAdaptiveProgram
universe u
variable {Ω : Type u} [MeasurableSpace Ω]

theorem klToSeeds (P : DirApproxParams) {d : ℕ} {f : Ω → DirApproxV3KLFlat P (Fin d)}
    (hf : Measurable f) : Measurable (fun w => dirApproxV3KLToSeeds (f w)) := by
  have he (slot : DirApproxV3KLSlot P) : Measurable (fun w => f w slot) :=
    (measurable_pi_apply slot).comp hf
  apply klSeeds_mk
  · apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    cases j using Fin.cases
    · have hs : Measurable (fun w => f w .startCov) := he .startCov
      simpa only [dirApproxV3KLToSeeds, Fin.cases_zero, Function.comp_def] using
        (measurable_pi_apply i).comp hs
    · rename_i l
      have hs : Measurable (fun w => f w (.eulerCov l)) := he (.eulerCov l)
      simpa only [dirApproxV3KLToSeeds, Fin.cases_succ, Function.comp_def] using
        (measurable_pi_apply i).comp hs
  · apply Measurable.of_eval
    intro k
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    by_cases hk : k < P.K
    · simpa only [dirApproxV3KLToSeeds, dite_eq_left hk, dirApproxV3KLFiberSpace] using he (.node ⟨k, hk⟩ i j)
    · simpa only [dirApproxV3KLToSeeds, dite_eq_right hk] using
        (measurable_const : Measurable (fun _ : Ω => (0 : Euc d)))
  · apply Measurable.of_eval
    intro k
    apply Measurable.of_eval
    intro p
    apply Measurable.of_eval
    intro i
    by_cases hk : k < P.K
    · have hs : Measurable (fun w => f w (.auxCov ⟨k, hk⟩ p)) := he (.auxCov ⟨k, hk⟩ p)
      simpa only [dirApproxV3KLToSeeds, dite_eq_left hk, Function.comp_def] using
        (measurable_pi_apply i).comp hs
    · simpa only [dirApproxV3KLToSeeds, dite_eq_right hk] using
        (measurable_const : Measurable (fun _ : Ω => (0 : Euc d)))
  · exact Measurable.of_eval fun i => Measurable.of_eval fun j => he (.validation i j)

variable (T : EarlyChoiceV3A) (data : ProblemData) (sched : ReferenceSchedule T.c data)
local notation "S" => T.S data sched

theorem adaptiveCoarse (p : Σ _ : ℕ, ℕ) {z : Ω → Pt S} {sd : Ω → Seeds S}
    (hz : Measurable z) (hsd : Measurable sd) :
    FamilyMeasurable (fun w => coarseProg S p (z w) (sd w))
      (zeroCoarseResult (T.S data sched).data.d (schedParams S ((Gr S).mesh p.1))) :=
  klCoarse _ _ _ _ _ hz (klToSeeds _ ((measurable_seedAt p).comp hsd))

instance pendingOptionSpace : MeasurableSpace (Option (Pending T data sched)) :=
  MeasurableSpace.comap (Equiv.optionEquivSumPUnit.{0,0} (Pending T data sched)) inferInstance

def zeroState : State T data sched := (default, none)

theorem pending_some {m : Ω → Pending T data sched} (hm : Measurable m) :
    Measurable (fun w => some (m w)) := measurable_comap_iff.mpr (measurable_inl.comp hm)

theorem pending_value {m : Ω → Option (Pending T data sched)} (hm : Measurable m) :
    Measurable (fun w => (m w).getD (0, none)) := by
  have h : Measurable (fun p : Pending T data sched ⊕ PUnit =>
      p.elim id (fun _ => (0, none))) := measurable_id.sumElim measurable_const
  convert h.comp (measurable_comap_iff.mp hm) using 1
  funext w
  dsimp only [Function.comp_def]
  cases m w <;> rfl

theorem pending_isSome {m : Ω → Option (Pending T data sched)} (hm : Measurable m) :
    Measurable (fun w => (m w).isSome) := by
  have h : Measurable (fun p : Pending T data sched ⊕ PUnit =>
      p.elim (fun _ => true) (fun _ => false)) := measurable_const.sumElim measurable_const
  convert h.comp (measurable_comap_iff.mp hm) using 1
  funext w
  dsimp only [Function.comp_def]
  cases m w <;> rfl

theorem adaptiveCorrector (c : Item) {z cache : Ω → Pt S}
    {stored : Ω → CoarseStored (T.S data sched).J (Fin (T.S data sched).data.d)} {row : Ω → CΩ T data sched}
    (hz : Measurable z) (hc : Measurable cache) (hst : Measurable stored) (hr : Measurable row) :
    FamilyMeasurable (fun w => storedCorrectorProgram (T.S data sched).sched.common.two_le_J
      (cS T data sched c) (cH T data sched c) (cEta T data sched c) (cR T data sched c)
      (z w) (cache w) (stored w) (cM T data sched c) (cK T data sched c) (row w c)) 0 :=
  storedCorrector _ _ _ _ _ _ _ hz hc hst ((measurable_pi_apply c).comp hr)

/-- A transparent fixed-item view used only for countable measurable selection. -/
def readyAt (N : ℕ) (c : Item) (r : Rec S) (sd : Seeds S) :
    ScoreProgram (Fin (T.S data sched).data.d) (State T data sched) :=
  if ¬ Item.valid S c then .done (readyControl S N r sd false, none)
  else if OutOfBudget S N r.Q then .done (readyControl S N r sd false, none)
  else if c.1 = 1 then
    (dirApproxV3CacheProgram (cS T data sched c) r.z).map fun value =>
      (readyControl S N r sd true, some (value, none))
  else
    (coarseProg S (Item.toCoarse c) r.z sd).map fun prepared =>
      (readyControl S N r sd prepared.accepted,
        if prepared.accepted then some (prepared.prefixResult.cache, prepared.stored) else none)

theorem readyAt_family (N : ℕ) (c : Item) :
    FamilyMeasurable (fun w : Rec S × Seeds S => readyAt T data sched N c w.1 w.2)
      (zeroState T data sched) := by
  have hcontrol (b : Bool) : Measurable (fun w : Rec S × Seeds S => readyControl S N w.1 w.2 b) :=
    (measurable_readyControl S N).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hno : FamilyMeasurable (d := (T.S data sched).data.d) (fun w : Rec S × Seeds S =>
      ScoreProgram.done (readyControl S N w.1 w.2 false, (none : Option (Pending T data sched))))
      (zeroState T data sched) := done _ ((hcontrol false).prodMk measurable_const)
  by_cases hv : Item.valid S c
  · have hlocal : FamilyMeasurable (fun w : Rec S × Seeds S =>
        if c.1 = 1 then
          (dirApproxV3CacheProgram (cS T data sched c) w.1.z).map fun value =>
            (readyControl S N w.1 w.2 true, some (value, (none : CoarseStored (T.S data sched).J (Fin (T.S data sched).data.d))))
        else (coarseProg S (Item.toCoarse c) w.1.z w.2).map fun prepared =>
          (readyControl S N w.1 w.2 prepared.accepted,
            if prepared.accepted then some (prepared.prefixResult.cache, prepared.stored) else none))
        (zeroState T data sched) := by
      by_cases hb : c.1 = 1
      · simp only [ite_eq_left hb]
        exact map _ _ 0 (zeroState T data sched)
          (cache (s := fun _ : Rec S × Seeds S => cS T data sched c) measurable_const
            ((measurable_recz S).comp measurable_fst))
          (((hcontrol true).comp measurable_fst).prodMk
            (pending_some T data sched (measurable_snd.prodMk measurable_const)))
      · simp only [ite_eq_right hb]
        have hp := adaptiveCoarse T data sched (Item.toCoarse c)
          ((measurable_recz S).comp measurable_fst) (measurable_snd : Measurable (Prod.snd : Rec S × Seeds S → _))
        exact map _ _ _ (zeroState T data sched) hp
          (((measurable_readyControl S N).comp (measurable_fst.fst.prodMk
            (measurable_fst.snd.prodMk (coarse_accepted measurable_snd)))).prodMk
            (Measurable.ite ((coarse_accepted measurable_snd) (measurableSet_singleton true))
              (pending_some T data sched ((prefix_cache (coarse_prefix measurable_snd)).prodMk
                (coarse_stored measurable_snd))) measurable_const))
    have hbudget : MeasurableSet {w : Rec S × Seeds S | OutOfBudget S N w.1.Q} :=
      (Set.to_countable {q : ℕ | OutOfBudget S N q}).measurableSet.preimage (by fun_prop)
    simpa only [readyAt, hv, not_true_eq_false, ite_false, Set.mem_ofPred_eq] using
      ite (zeroState T data sched) hbudget hno hlocal
  · simpa only [readyAt, hv, not_false_eq_true, ite_true] using hno

theorem ready (N : ℕ) :
    FamilyMeasurable (fun w : Rec S × Seeds S => readyProgram T data sched N w.1 w.2)
      (zeroState T data sched) := by
  have hp := select
    (fun (c : Item) (w : Rec S × Seeds S) => readyAt T data sched N c w.1 w.2)
    (zeroState T data sched) (readyAt_family T data sched N)
    (fun w : Rec S × Seeds S => w.1.cur) ((measurable_cur S).comp measurable_fst)
  convert hp using 1
  funext w
  rfl

end DiffusionLower.Companion.ProgramMeasurability
