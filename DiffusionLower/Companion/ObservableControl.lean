import SqrtDiffusion.Algorithm.V3SamplerDef

/-!
# The implemented adaptive control ignores analysis-only exception flags

Erasing the exception coordinate preserves every observable update of the
implementation. `readyControl` uses only the public record, fresh private
seeds, and a supplied test decision. It has no prior or field argument.
This is a deterministic control identity, not an executable global sampler or
a claim identifying a whole seeded execution with a history law.

Contract independently reviewed by sec6_upper and released by the coordinator.
The existing `Rec.erase` erases the default-output bit for a different purpose;
the operation here preserves that bit and erases only the exception bit.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical

namespace DiffusionLower.Companion.ObservableControl

open SqrtDiffusion SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Algorithm.V3Sampler SqrtDiffusion.Algorithm.V3Comparison

variable (S : SqrtDiffusion.Parameters.DirApproxSchedData)

/-- Remove only the analytical exception bit, keeping the actual output choice. -/
def eraseException (r : Rec S) : Rec S :=
  Rec.mk r.phase r.cur r.z r.Q r.halt false r.dflt r.sd

@[simp] theorem eraseException_idem (r : Rec S) :
    eraseException S (eraseException S r) = eraseException S r := rfl

theorem measurable_eraseException : Measurable (eraseException S) :=
  measurable_mkRec S (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    measurable_const (by fun_prop) (by fun_prop)

/-- Current item, reserved-round count, halt reason, default bit and test decision. -/
abbrev ControlKey := Item × ℕ × ℕ × Bool × Bool

/-- The literal ready-round updates, using only countable control data. -/
def readyControlG (N : ℕ) (k : ControlKey) (x : Pt S × Seeds S) : Rec S :=
  if ¬ Item.valid S k.1 then Rec.mk 4 k.1 x.1 k.2.1 k.2.2.1 false k.2.2.2.1 x.2
  else if OutOfBudget S N k.2.1 then Rec.mk 3 k.1 x.1 k.2.1 1 false k.2.2.2.1 x.2
  else if k.1.1 = 1 then Rec.mk 2 k.1 x.1 (k.2.1 + 1) k.2.2.1 false k.2.2.2.1 x.2
  else if k.2.2.2.2 then Rec.mk 2 k.1 x.1 (k.2.1 + 1) k.2.2.1 false k.2.2.2.1 x.2
  else if Item.refinable S k.1 then
    Rec.mk 1 (Item.left k.1) x.1 (k.2.1 + 1) k.2.2.1 false k.2.2.2.1 x.2
  else Rec.mk 3 k.1 x.1 (k.2.1 + 1) 2 false k.2.2.2.1 x.2

/-- Field-free ready control, after the counted precursor supplies its decision. -/
def readyControl (N : ℕ) (r : Rec S) (sd : Seeds S) (accepted : Bool) : Rec S :=
  readyControlG S N (r.cur, r.Q, r.halt, r.dflt, accepted) (r.z, sd)

theorem measurable_readyControlG (N : ℕ) (k : ControlKey) :
    Measurable (readyControlG S N k) := by
  unfold readyControlG
  split_ifs <;>
    exact measurable_mkRec S measurable_const measurable_const measurable_fst measurable_const
      measurable_const measurable_const measurable_const measurable_snd

theorem measurable_readyControl (N : ℕ) :
    Measurable (fun a : Rec S × (Seeds S × Bool) => readyControl S N a.1 a.2.1 a.2.2) := by
  have hG : Measurable (fun a : (Pt S × Seeds S) × ControlKey => readyControlG S N a.2 a.1) :=
    measurable_from_prod_countable_left (fun k => measurable_readyControlG S N k)
  exact hG.comp (by
    change Measurable (fun a : Rec S × (Seeds S × Bool) =>
      ((a.1.z, a.2.1), (a.1.cur, a.1.Q, a.1.halt, a.1.dflt, a.2.2)))
    fun_prop)

/-- The prior-dependent exception tests disappear exactly, without a good-event premise. -/
theorem eraseException_readyG (prior : Measure (Pt S)) [IsProbabilityMeasure prior]
    (score : ℝ → Pt S → Pt S) (N : ℕ) (r : Rec S) (sd : Seeds S) :
    eraseException S (readyG S prior score N (readyKey S r) (r.z, sd)) =
      readyControl S N r sd (accDec S score (Item.toCoarse r.cur) r.z sd) := by
  unfold readyG readyKey readyControl readyControlG eraseException
  split_ifs <;> rfl

theorem readyControl_eraseException (N : ℕ) (r : Rec S) (sd : Seeds S) (accepted : Bool) :
    readyControl S N (eraseException S r) sd accepted = readyControl S N r sd accepted := rfl

theorem eraseException_initRec (z : Pt S) :
    eraseException S (initRec S z) = initRec S z := rfl

theorem eraseException_corrRec (r : Rec S) (z' : Pt S) :
    eraseException S (corrRec S r z') = corrRec S (eraseException S r) z' := rfl

theorem eraseException_haltImpl (r : Rec S) :
    eraseException S (haltImpl S r) = haltImpl S (eraseException S r) := rfl

/-- The recorded default-output decision remains observable. -/
def recordOutput (r : Rec S) : Pt S :=
  if r.dflt then 0 else Real.sqrt S.data.delta • r.z

theorem recordOutput_eraseException (r : Rec S) :
    recordOutput S (eraseException S r) = recordOutput S r := rfl

theorem outFun_eq_recordOutput (n : ℕ) (x : RecHist S n) :
    outFun n x = recordOutput S (lastRec n x) := rfl

theorem outFun_eraseException (n : ℕ) (x : RecHist S n) :
    outFun n (fun i => eraseException S (x i)) = outFun n x := rfl

end DiffusionLower.Companion.ObservableControl
