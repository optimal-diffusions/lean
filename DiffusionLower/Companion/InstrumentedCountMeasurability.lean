import DiffusionLower.Companion.ProgramAdaptiveLocalMeasurability
import DiffusionLower.Companion.ProgramMixture

/-! # Measurability of the literal instrumented count

The original count is measured on every record and arbitrary corrector tape.
Concrete raw-prefix local families supply actual trace measurability; no
history-law or desired count conclusion is a premise. Field-dependent
corrector cache expressions occur only in these proof-side source costs.
-/
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1200000
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace DiffusionLower.Companion.InstrumentedCountMeasurability
open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Algorithm
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.Execution.ScoreProgram
open SqrtDiffusion.Algorithm.V3Sampler SqrtDiffusion.Algorithm.V3ClaimAWire
open SqrtDiffusion.Algorithm.DirectApprox
open KLResultRecords CachedLocalProgram ProgramMeasurability

variable (T : EarlyChoiceV3A) (data : ProblemData) (sched : ReferenceSchedule T.c data)
local notation "S" => T.S data sched
variable (score : ℝ → Pt (T.S data sched) → Pt (T.S data sched))
  (hscore : Measurable (Function.uncurry score))
include hscore
attribute [local irreducible] SqrtDiffusion.Algorithm.V3ClaimAWire.corrProg

/-- Mapping only the result to zero preserves the entire actual coarse trace. -/
theorem coarseCalls_measurable (p : Σ _ : ℕ, ℕ) :
    Measurable (fun a : Pt S × Seeds S => (coarseCalls S score p a.1 a.2 : ℝ≥0∞)) := by
  have hp := adaptiveCoarse T data sched p (measurable_fst : Measurable (Prod.fst : Pt S × Seeds S → _)) measurable_snd
  have hz := ProgramMeasurability.map _ (fun _ => (0 : Pt S))
    (zeroCoarseResult (T.S data sched).data.d (schedParams S ((Gr S).mesh p.1))) 0 hp measurable_const
  simpa only [coarseCalls, run_map] using ProgramMixture.measurable_count _ hz score hscore

theorem itemCalls_fixed (c : Item) :
    Measurable (fun a : Pt S × Seeds S => (itemCalls S score c a.1 a.2 : ℝ≥0∞)) := by
  by_cases hc : c.1 = 1
  · simpa only [itemCalls, hc, ite_true, bndCalls_eq, Nat.cast_one] using
      (measurable_const : Measurable (fun _ : Pt S × Seeds S => (1 : ℝ≥0∞)))
  · simpa only [itemCalls, hc, ite_false] using coarseCalls_measurable T data sched score hscore (Item.toCoarse c)

theorem itemCalls_measurable :
    Measurable (fun a : (Pt S × Seeds S) × Item => (itemCalls S score a.2 a.1.1 a.1.2 : ℝ≥0∞)) := by
  apply measurable_from_prod_countable_left
  intro c
  exact itemCalls_fixed T data sched score hscore c

/-- The score-dependent source program is used only to measure its literal
cost; actual executable constructors continue to receive retained data. -/
theorem corrProg_family (c : Item) :
    FamilyMeasurable (fun a : (Pt S × Seeds S) × CΩ T data sched =>
      corrProg T data sched score c a.1 a.2) 0 := by
  by_cases hv : Item.valid S c
  · have hp := adaptiveCorrector T data sched c
      (measurable_fst.fst : Measurable (fun a : (Pt S × Seeds S) × CΩ T data sched => a.1.1))
      ((measurable_cMean (T := T) (data := data) (sched := sched) score hscore c).comp measurable_fst)
      ((measurable_cStored (T := T) (data := data) (sched := sched) score hscore c).comp measurable_fst)
      measurable_snd
    simpa only [corrProg, hv, ite_true, storedCorrectorProgram, SqrtDiffusion.Simulation.OneCoin.correctorEqualSubdivision, Function.comp_def] using hp
  · simpa only [corrProg, hv, ite_false] using
      (ProgramMeasurability.done (d := (T.S data sched).data.d) 0 (measurable_fst.fst :
        Measurable (fun a : (Pt S × Seeds S) × CΩ T data sched => a.1.1)))

theorem corrCalls_fixed (c : Item) :
    Measurable (fun a : (Pt S × Seeds S) × CΩ T data sched =>
      ((corrCP (T := T) (data := data) (sched := sched) score hscore).calls c a.1 a.2 : ℝ≥0∞)) :=
  ProgramMixture.measurable_count _ (corrProg_family T data sched score hscore c) score hscore

theorem corrCalls_measurable :
    Measurable (fun a : ((Pt S × Seeds S) × CΩ T data sched) × Item =>
      ((corrCP (T := T) (data := data) (sched := sched) score hscore).calls a.2 a.1.1 a.1.2 : ℝ≥0∞)) := by
  apply measurable_from_prod_countable_left
  intro c
  exact corrCalls_fixed T data sched score hscore c

universe u
variable {Ω : Type u} [MeasurableSpace Ω]

theorem predCost_measurable (N i : ℕ) {r : Ω → ℕ → Rec S} (hr : Measurable r) :
    Measurable (fun a => (predCost score N (r a) i : ℝ≥0∞)) := by
  classical
  have hcur := (measurable_pi_apply i).comp hr
  have hnxt := (measurable_pi_apply (i + 1)).comp hr
  have hk : Measurable (fun a => ((r a i).phase, (r a i).cur, (r a i).Q)) :=
    ((measurable_phase S).comp hcur).prodMk
      (((measurable_cur S).comp hcur).prodMk (by fun_prop))
  have hguard : MeasurableSet {a | Exec (N := N) (r a) i} := by
    exact hk ((Set.to_countable _).measurableSet : MeasurableSet
      {k : ℕ × Item × ℕ | k.1 = 1 ∧ Item.valid S k.2.1 ∧ ¬ OutOfBudget S N k.2.2})
  have hm := (itemCalls_measurable T data sched score hscore).comp
    ((((measurable_recz S).comp hcur).prodMk ((measurable_recsd S).comp hnxt)).prodMk
      ((measurable_cur S).comp hcur))
  simp only [predCost, Nat.cast_ite, Nat.cast_zero]
  exact Measurable.ite hguard (by simpa only [Function.comp_def] using hm) measurable_const

theorem corrCost_measurable (i : ℕ) {r : Ω → ℕ → Rec S} {tape : Ω → ℕ → CΩ T data sched}
    (hr : Measurable r) (ht : Measurable tape) :
    Measurable (fun a => (corrCost score (corrCP (T := T) (data := data) (sched := sched) score hscore)
      (r a) (tape a) i : ℝ≥0∞)) := by
  classical
  have hc := (measurable_pi_apply i).comp hr
  have hm := (corrCalls_measurable T data sched score hscore).comp
    (((((measurable_recz S).comp hc).prodMk ((measurable_recsd S).comp hc)).prodMk
      ((measurable_pi_apply i).comp ht)).prodMk ((measurable_cur S).comp hc))
  simp only [corrCost, Nat.cast_ite, Nat.cast_zero]
  exact Measurable.ite (((measurable_phase S).comp hc) (measurableSet_singleton 2))
    (by simpa only [Function.comp_def] using hm) measurable_const

theorem execCalls_measurable (N n : ℕ) {r : Ω → ℕ → Rec S} {tape : Ω → ℕ → CΩ T data sched}
    (hr : Measurable r) (ht : Measurable tape) :
    Measurable (fun a => (execCalls score N (corrCP (T := T) (data := data) (sched := sched) score hscore)
      (r a) (tape a) n : ℝ≥0∞)) := by
  simpa only [execCalls, Nat.cast_sum, Nat.cast_add, Pi.add_apply] using
    Finset.measurable_sum (Finset.Ico 1 n) fun i _ =>
      (predCost_measurable T data sched score hscore N i hr).add
        (corrCost_measurable T data sched score hscore i hr ht)

/-- The complete original-history integrand, including rr's default outside
its finite coordinates, is measurable without any reachable-state premise. -/
theorem history_execCalls_measurable (N : ℕ) :
    Measurable (fun a : RecHist S (nMax S) × (ℕ → CΩ T data sched) =>
      (execCalls score N (corrCP (T := T) (data := data) (sched := sched) score hscore)
        (rr a.1) a.2 (nMax S) : ℝ≥0∞)) :=
  execCalls_measurable T data sched score hscore N (nMax S)
    (Measurable.of_eval fun i => (measurable_rr i).comp measurable_fst) measurable_snd

end DiffusionLower.Companion.InstrumentedCountMeasurability
