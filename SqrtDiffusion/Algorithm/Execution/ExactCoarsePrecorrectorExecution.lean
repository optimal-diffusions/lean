import SqrtDiffusion.Algorithm.Execution.CoarseFalseProbability
import SqrtDiffusion.Algorithm.Execution.CoarseDecisions
import SqrtDiffusion.Algorithm.Execution.CoarseQueryDomain

/-! # Original-address coarse pre-corrector: physical counts, T4 identity, law and probability -/
noncomputable section
set_option maxHeartbeats 800000
namespace SqrtDiffusion.Algorithm
open MeasureTheory Execution ScoreProgram Set
open scoped ENNReal
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ schedule.hC)
variable (Cstar : ℝ)

def exactCoarsePrecorrectorProgram (a : ExactCoarsePrefixAddress schedule x hx0 hx1)
    (z : ExactControllerValue data) (g0 g1 : Fin schedule.common.J → ExactControllerValue data)
    (gs : Fin schedule.common.J → Posterior.HullIndex schedule.common.J →
      Fin schedule.common.J → ExactControllerValue data) :
    ScoreProgram (Fin data.d) (CoarsePreparedResult schedule.common.J (Fin data.d)) :=
  let cell := exactCoarsePrefixCell schedule x hx0 hx1 a
  coarsePrecorrectorProgram schedule.common.two_le_J cell.left cell.length Cstar z
    (1 / schedule.common.L2 ^ 2) (schedule.tolerance cell.length) schedule.common.L2⁻¹ g0 g1 gs

variable (a : ExactCoarsePrefixAddress schedule x hx0 hx1) (z : ExactControllerValue data)
variable (g0 g1 : Fin schedule.common.J → ExactControllerValue data)
variable (gs : Fin schedule.common.J → Posterior.HullIndex schedule.common.J →
  Fin schedule.common.J → ExactControllerValue data)

theorem exactCoarsePrecorrector_atMost :
    CallsAtMost (2 * schedule.common.J ^ 4 + 3 * schedule.common.J ^ 3 + 2 * schedule.common.J + 2)
      (exactCoarsePrecorrectorProgram schedule x hx0 hx1 Cstar a z g0 g1 gs) := by
  rw [← coarsePreparedAllowance_eq]
  exact coarsePrecorrectorProgram_atMost _ _ _ _ _ _ _ _ _ _ _

theorem exactCoarsePrecorrector_replies_count {out : CoarsePreparedResult schedule.common.J (Fin data.d)}
    {trace : List (ScoreEvent (Fin data.d))}
    (hr : Replies (exactCoarsePrecorrectorProgram schedule x hx0 hx1 Cstar a z g0 g1 gs) out trace) :
    trace.length = out.1.queryCount + coarseRecordsCost out.2.2.2.2 :=
  coarsePrecorrector_replies_count _ _ _ _ _ _ _ _ _ _ _ hr

theorem exactCoarsePrecorrector_prepared_count {out : CoarsePreparedResult schedule.common.J (Fin data.d)}
    {trace : List (ScoreEvent (Fin data.d))}
    (hr : Replies (exactCoarsePrecorrectorProgram schedule x hx0 hx1 Cstar a z g0 g1 gs) out trace)
    (hp : out.2.2.1 = true) :
    trace.length = 2 * schedule.common.J ^ 4 + 3 * schedule.common.J ^ 3 + 2 * schedule.common.J + 2 := by
  rw [← coarsePreparedAllowance_eq]
  exact coarsePrecorrector_prepared_count _ _ _ _ _ _ _ _ _ _ _ hr hp

theorem exactCoarsePrecorrector_aux_rejection_count {out : CoarsePreparedResult schedule.common.J (Fin data.d)}
    {trace : List (ScoreEvent (Fin data.d))}
    (hr : Replies (exactCoarsePrecorrectorProgram schedule x hx0 hx1 Cstar a z g0 g1 gs) out trace)
    (hp : out.1.isReady = true) (hf : out.2.2.1 = false) :
    ∃ k l before last, k < schedule.common.J ∧ l < 2 * schedule.common.J ^ 2 ∧ before.length = k ∧
      out.2.2.2.2 = before ++ [last] ∧ last.2.1 = false ∧ last.2.2.length = l + 1 ∧
      trace.length = 2 + 2 * schedule.common.J + k * coarseRoundAllowance schedule.common.J +
        schedule.common.J ^ 2 + (l + 1) * (schedule.common.J + 1) :=
  coarsePrecorrector_aux_rejection_count _ _ _ _ _ _ _ _ _ _ _ hr hp hf

theorem exactCoarsePrecorrector_prefix_return {trace : List (ScoreEvent (Fin data.d))}
    {tail : ScoreProgram (Fin data.d) (CoarsePreparedResult schedule.common.J (Fin data.d))}
    (hp : Prefix (exactCoarsePrecorrectorProgram schedule x hx0 hx1 Cstar a z g0 g1 gs) trace tail)
    (hc : trace.length = 2 * schedule.common.J ^ 4 + 3 * schedule.common.J ^ 3 + 2 * schedule.common.J + 2) :
    ∃ out, tail = .done out :=
  (exactCoarsePrecorrector_atMost schedule x hx0 hx1 Cstar a z g0 g1 gs).prefix_done hp hc

variable (score : ℝ → ExactControllerValue data → ExactControllerValue data)

theorem exactCoarsePrecorrector_completed :
    ∃ out trace, run score (exactCoarsePrecorrectorProgram schedule x hx0 hx1 Cstar a z g0 g1 gs) = (out, trace) ∧
      Replies (exactCoarsePrecorrectorProgram schedule x hx0 hx1 Cstar a z g0 g1 gs) out trace ∧
      trace.length = out.1.queryCount + coarseRecordsCost out.2.2.2.2 ∧
      trace.length ≤ 2 * schedule.common.J ^ 4 + 3 * schedule.common.J ^ 3 + 2 * schedule.common.J + 2 := by
  refine ⟨_, _, rfl, run_replies _ _, ?_, ?_⟩
  · exact exactCoarsePrecorrector_replies_count schedule x hx0 hx1 Cstar a z g0 g1 gs (run_replies _ _)
  · exact (exactCoarsePrecorrector_atMost schedule x hx0 hx1 Cstar a z g0 g1 gs).run_length score

theorem exactCoarsePrecorrector_source (u : ℝ)
    (hp : (run score (exactCoarsePrecorrectorProgram schedule x hx0 hx1 Cstar a z g0 g1 gs)).1.2.2.1 = true) :
    let cell := exactCoarsePrefixCell schedule x hx0 hx1 a
    let out := (run score (exactCoarsePrecorrectorProgram schedule x hx0 hx1 Cstar a z g0 g1 gs)).1
    coarseStoredEval schedule.common.two_le_J cell.left cell.length z out.1.cache out.2.2.2.1 u =
      Predictor.directCoarseFieldPredictor schedule.common.two_le_J cell.left cell.length z
        (Oracle.normalizedField score) u :=
  run_coarsePrecorrector_source _ _ _ _ _ _ _ _ _ _ _ _ u hp

theorem exactCoarsePrecorrector_query_domain (e : ScoreEvent (Fin data.d))
    (he : e ∈ (run score (exactCoarsePrecorrectorProgram schedule x hx0 hx1 Cstar a z g0 g1 gs)).2) :
    e.1.time ∈ Icc schedule.common.uMin schedule.common.uMax ∧
      e.1.variance ∈ Icc data.delta schedule.common.T := by
  obtain ⟨hs, hh, _, _, hu⟩ := exactCoarsePrefixCell_geometry schedule x hx0 hx1 a
  have ht := run_coarsePrecorrector_query_time schedule.common.two_le_J _ _ Cstar z _ _ score hh
    _ g0 g1 gs e he
  have htime : e.1.time ∈ Icc schedule.common.uMin schedule.common.uMax := by
    have hstart := Predictor.directCoarseStartup_pos schedule.common.J hh
    rcases ht with ht | ht | ht
    · rw [ht]; constructor <;> linarith
    · rw [ht]; constructor <;> linarith
    · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact ⟨htime, schedule.common.noiseVariance_mem htime⟩

omit z g0 g1 gs in
theorem measurable_exactCoarsePrecorrector (hscore : Measurable (Function.uncurry score)) :
    Measurable (fun q : ExactControllerValue data × CoarseSeed schedule.common.J (Fin data.d) =>
      run score (exactCoarsePrecorrectorProgram schedule x hx0 hx1 Cstar a q.1 q.2.1.1 q.2.1.2
        (fun i k => q.2.2 (i, k)))) := by
  let cell := exactCoarsePrefixCell schedule x hx0 hx1 a
  exact measurable_coarseHistoryRun schedule.common.two_le_J cell.left cell.length Cstar
    (1 / schedule.common.L2 ^ 2) (schedule.tolerance cell.length) schedule.common.L2⁻¹ score id
    hscore measurable_id

variable {H : Type*} [MeasurableSpace H]

def exactCoarsePrecorrectorHistoryFalseEvent (prior : Measure (ExactControllerValue data))
    [IsProbabilityMeasure prior] (z : H → ExactControllerValue data) :
    Set (H × CoarseSeed schedule.common.J (Fin data.d)) :=
  let cell := exactCoarsePrefixCell schedule x hx0 hx1 a
  coarseHistoryFalseEvent schedule.common.two_le_J prior cell.left cell.length Cstar
    (1 / schedule.common.L2 ^ 2) (schedule.tolerance cell.length) schedule.common.L2⁻¹ z

omit z g0 g1 gs score in
/-- All scalar guards are discharged by the already approved original schedule calibration. -/
theorem exactCoarsePrecorrectorHistoryFalseEvent_probability_le (hcal : Parameters.FullReservationCalibration c)
    (μ : Measure H) [IsFiniteMeasure μ] (prior : Measure (ExactControllerValue data)) [IsProbabilityMeasure prior]
    (hp : MemLp id 2 prior) (hm : ∫ y, ‖y‖ ^ 2 ∂prior ≤ (data.d : ℝ))
    (z : H → ExactControllerValue data) (hz : Measurable z) :
    (μ.prod (coarseSeedLaw schedule.common.J))
      (exactCoarsePrecorrectorHistoryFalseEvent schedule x hx0 hx1 Cstar a prior z) ≤
        μ univ * ENNReal.ofReal (8 * ((schedule.common.J : ℝ) ^ 3 + 1) *
          Real.exp (-(schedule.common.J : ℝ) / 16)) := by
  obtain ⟨_, _, hlo, hhi, _⟩ := exactCoarsePrefixCell_geometry schedule x hx0 hx1 a
  obtain ⟨hh, hu, hd, hdo, hdl, he, hmar⟩ := schedule.prefix_test_guards hcal hlo hhi
  have hm' : ∫ y, ‖y‖ ^ 2 ∂prior ≤ (Fintype.card (Fin data.d) : ℝ) := by simpa using hm
  let cell := exactCoarsePrefixCell schedule x hx0 hx1 a
  exact coarseHistoryFalseEvent_probability_le schedule.common.two_le_J μ prior hp hm'
    cell.left cell.length Cstar (1 / schedule.common.L2 ^ 2) (schedule.tolerance cell.length)
    schedule.common.L2⁻¹ z hz hh hu hd hdo hdl he hmar

omit z g0 g1 gs score in
theorem measurableSet_exactCoarsePrecorrectorHistoryFalseEvent
    (prior : Measure (ExactControllerValue data)) [IsProbabilityMeasure prior]
    (z : H → ExactControllerValue data) (hz : Measurable z) :
    MeasurableSet (exactCoarsePrecorrectorHistoryFalseEvent schedule x hx0 hx1 Cstar a prior z) := by
  let cell := exactCoarsePrefixCell schedule x hx0 hx1 a
  exact measurableSet_coarseHistoryFalseEvent schedule.common.two_le_J prior cell.left cell.length Cstar
    (1 / schedule.common.L2 ^ 2) (schedule.tolerance cell.length) schedule.common.L2⁻¹ z hz

end SqrtDiffusion.Algorithm
