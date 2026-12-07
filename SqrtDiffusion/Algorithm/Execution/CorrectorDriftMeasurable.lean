import SqrtDiffusion.Algorithm.Execution.CorrectorDriftProgram

/-! # Joint measurability of the actual result and complete raw trace -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Set MeasureTheory
universe u v
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable {α : Type v} [MeasurableSpace α]
variable {z m x : α → EuclideanSpace ℝ ι} {stored : α → CorrectorStored J ι} {sigma : α → ℝ}
variable (hz : Measurable z) (hm : Measurable m) (hx : Measurable x)
variable (hp : Measurable stored) (hs : Measurable sigma)

include hz hm hp hs in
theorem measurable_correctorDriftReply {y : α → E} (hy : Measurable y) :
    Measurable (fun p => correctorDriftReply hJ s h eta R (z p) (m p) (stored p) (sigma p) (y p)) := by
  have ht := (measurable_correctorInverseClock eta).comp hs
  exact (ht.const_mul (-eta)).exp.smul
    (measurable_correctorClip measurable_const
      ((hy.sub (measurable_correctorGuidingMean hJ s h eta hz hm hp (measurable_const.add ht))).const_smul (1 + eta)))

include hz hm hx hp hs in
theorem measurable_correctorDriftQuery :
    Measurable (fun p => correctorDriftQuery hJ s h eta (z p) (m p) (stored p) (sigma p) (x p)) :=
  measurable_scoreQuery (measurable_const.add ((measurable_correctorInverseClock eta).comp hs))
    (measurable_correctorQueryPoint hJ s h eta hz hm hx hp hs)

variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
variable (hscore : Measurable (Function.uncurry score))
include hscore hz hm hx hp hs

theorem measurable_correctorDriftCore_result :
    Measurable (fun p => (run score (correctorDriftCore hJ s h eta R
      (z p) (m p) (stored p) (sigma p) (x p))).1) := by
  simp only [run_correctorDriftCore, Oracle.ScoreEvaluation.evaluate_eq]
  exact measurable_correctorDriftReply hJ s h eta R hz hm hp hs
    ((Oracle.measurable_normalizedField hscore).comp
      ((measurable_const.add ((measurable_correctorInverseClock eta).comp hs)).prodMk
        (measurable_correctorQueryPoint hJ s h eta hz hm hx hp hs)))

theorem measurable_correctorDriftCore_trace :
    Measurable (fun p => (run score (correctorDriftCore hJ s h eta R
      (z p) (m p) (stored p) (sigma p) (x p))).2) := by
  simp only [run_correctorDriftCore]
  apply measurable_finiteList_cons _ measurable_const
  exact measurable_scoreEvent_mk score hscore _ _
    (measurable_const.add ((measurable_correctorInverseClock eta).comp hs))
    (measurable_correctorQueryPoint hJ s h eta hz hm hx hp hs)

theorem measurable_correctorDriftCore_run :
    Measurable (fun p => run score (correctorDriftCore hJ s h eta R
      (z p) (m p) (stored p) (sigma p) (x p))) :=
  (measurable_correctorDriftCore_result hJ s h eta R hz hm hx hp hs score hscore).prodMk
    (measurable_correctorDriftCore_trace hJ s h eta R hz hm hx hp hs score hscore)

/-- Time, state, cache, starting point and every finite stored coordinate may vary. -/
theorem measurable_correctorDriftProgram_run :
    Measurable (fun p => run score (correctorDriftProgram hJ s h eta R
      (z p) (m p) (stored p) (sigma p) (x p))) := by
  have he (p : α) : run score (correctorDriftProgram hJ s h eta R
      (z p) (m p) (stored p) (sigma p) (x p)) =
      if sigma p ∈ Icc 0 (correctorClock eta h) then
        run score (correctorDriftCore hJ s h eta R (z p) (m p) (stored p) (sigma p) (x p)) else (0, []) := by
    by_cases ht : sigma p ∈ Icc 0 (correctorClock eta h) <;>
      simp only [correctorDriftProgram, ht, ↓reduceIte, run]
  simp only [he]
  exact (measurable_correctorDriftCore_run hJ s h eta R hz hm hx hp hs score hscore).ite
    (measurableSet_Icc.preimage hs) measurable_const

end SqrtDiffusion.Algorithm.Execution
