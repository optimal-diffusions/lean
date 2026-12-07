import DiffusionLower.Companion.ProgramMeasurability
import SqrtDiffusion.Algorithm.Execution.ScoreSequence
import SqrtDiffusion.Algorithm.Execution.ShortCircuitSequence
import SqrtDiffusion.Algorithm.Execution.FiniteListMeasurable

/-!
# Raw-prefix measurability of the actual finite program combinators

These lemmas concern the existing `ScoreProgram.sequence` and `untilReject`.
They keep all actual returned values, including the rejecting record. The
acceptance function may depend measurably on the earlier parameter and the
actual returned value. No fixed score field or execution-law premise occurs.

Section 2 of `SECTION6-LOCAL-MEASURABILITY-PLAN.md` was independently reviewed
by sec6_upper and released by the coordinator on 2026-10-17. The remaining
local predictor/corrector families are separate implementation obligations.
-/

noncomputable section
open MeasureTheory
open SqrtDiffusion.Algorithm.Execution
open scoped Classical

namespace DiffusionLower.Companion.ProgramMeasurability

universe u v
variable {d : ℕ} {Ω : Type u} {X : Type v}
  [MeasurableSpace Ω] [MeasurableSpace X]

/-- Ordered finite sequencing is measurable on every raw-reply prefix. -/
theorem sequence (n : ℕ) (p : Fin n → Ω → ScoreProgram (Fin d) X) (x0 : X)
    (hp : ∀ i, FamilyMeasurable (p i) x0) :
    FamilyMeasurable (fun a => ScoreProgram.sequence n (fun i => p i a))
      (fun _ : Fin n => x0) := by
  induction n with
  | zero =>
    exact done (fun _ : Fin 0 => x0) measurable_const
  | succ n ih =>
    have ht := ih (fun i => p i.succ) (fun i => hp i.succ)
    have ht' : FamilyMeasurable
        (fun a : Ω × X => ScoreProgram.sequence n (fun i => p i.succ a.1))
        (fun _ : Fin n => x0) := ht.precomp measurable_fst
    have hm : Measurable (fun a : (Ω × X) × (Fin n → X) =>
        (fun i : Fin (n + 1) => Fin.cases (motive := fun _ => X) a.1.2 a.2 i)) := by
      apply Measurable.of_eval
      intro i
      cases i using Fin.cases
      · exact measurable_fst.snd
      · rename_i j
        exact (measurable_pi_apply j).comp measurable_snd
    exact bind (p 0)
      (fun a : Ω × X => (ScoreProgram.sequence n (fun i => p i.succ a.1)).map
        (fun tail i => Fin.cases (motive := fun _ => X) a.2 tail i)) x0
      (fun _ : Fin (n + 1) => x0) (hp 0)
      (map _ _ (fun _ : Fin n => x0) (fun _ : Fin (n + 1) => x0) ht' hm)

/-- Short-circuit tests retain the actual reached prefix, including the first
rejected value, on every raw-answer path. -/
theorem untilReject (n : ℕ) (p : Fin n → Ω → ScoreProgram (Fin d) X)
    (accept : Ω × X → Bool) (x0 : X)
    (hp : ∀ i, FamilyMeasurable (p i) x0) (haccept : Measurable accept) :
    FamilyMeasurable (fun a => ScoreProgram.untilReject (fun x => accept (a, x)) n
      (fun i => p i a)) (false, ([] : List X)) := by
  induction n with
  | zero => exact done (false, ([] : List X)) measurable_const
  | succ n ih =>
    have ht := ih (fun i => p i.succ) (fun i => hp i.succ)
    have ht' : FamilyMeasurable (fun a : Ω × X =>
        ScoreProgram.untilReject (fun x => accept (a.1, x)) n (fun i => p i.succ a.1))
        (false, ([] : List X)) := ht.precomp measurable_fst
    have hm : Measurable (fun a : (Ω × X) × (Bool × List X) =>
        (a.2.1, a.1.2 :: a.2.2)) :=
      measurable_snd.fst.prodMk (measurable_finiteList_cons measurable_fst.snd measurable_snd.snd)
    have hyes := map _ _ (false, ([] : List X)) (false, ([] : List X)) ht' hm
    have hno : FamilyMeasurable (d := d) (fun a : Ω × X =>
        ScoreProgram.done (false, [a.2])) (false, ([] : List X)) :=
      done _ (measurable_const.prodMk (measurable_finiteList_cons measurable_snd measurable_const))
    have hc := ite (false, ([] : List X)) (haccept (measurableSet_singleton true)) hyes hno
    exact bind (p 0)
      (fun a : Ω × X => if accept a then
        (ScoreProgram.untilReject (fun x => accept (a.1, x)) n (fun i => p i.succ a.1)).map
          (fun r : Bool × List X => (r.1, a.2 :: r.2))
        else .done (false, [a.2])) x0 (false, ([] : List X)) (hp 0)
      (by simpa only [Set.mem_preimage, Set.mem_singleton_iff] using hc)

end DiffusionLower.Companion.ProgramMeasurability
