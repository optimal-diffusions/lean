import SqrtDiffusion.Algorithm.Execution.DispatchFalseInvoice

/-! # The unchanged CP8 rate for an actual canonical-score coarse attempt -/
noncomputable section
namespace SqrtDiffusion.Algorithm
open MeasureTheory ProbabilityTheory Execution
open scoped ENNReal Classical
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
variable (Cstar : ℝ)
variable (prior : Measure (ExactControllerValue data)) [IsProbabilityMeasure prior]
local notation "C" => ExactCoarsePrefixAddress schedule shift hx0 hx1
local notation "M" => ExactControllerMemory schedule shift hx0 hx1
local notation "S" => CoarseSeed schedule.common.J (Fin data.d)

def dispatchFalseRate : ℝ :=
  8 * ((schedule.common.J : ℝ)^3 + 1) * Real.exp (-(schedule.common.J : ℝ) / 16)

theorem dispatchFalseRate_pos : 0 < dispatchFalseRate schedule := by
  unfold dispatchFalseRate
  positivity

/-- The actual stored result is classified, including its real short-circuit rejection. -/
def dispatchLocalFalseEvent (a : C) (d : M) : Set S :=
  {gs | dispatchAttemptFalse schedule shift hx0 hx1 prior d.value (.coarse a
    (dispatchLocalSeedRun schedule shift hx0 hx1 Cstar (exactVarianceScore prior) a d gs).1)}

theorem measurableSet_dispatchLocalFalseEvent (a : C) (d : M) :
    MeasurableSet (dispatchLocalFalseEvent schedule shift hx0 hx1 Cstar prior a d) := by
  have ho := measurable_dispatchLocalSeedRun_fixed schedule shift hx0 hx1 Cstar
    (exactVarianceScore prior) (measurable_exactVarianceScore prior) a d
  exact ((measurable_dispatchAttemptFalse schedule shift hx0 hx1 prior).comp
    (measurable_const.prodMk (measurable_dispatchAttempt_coarse measurable_const ho.fst))).setOf

/-- No assumption about the distribution of d.value is needed. -/
theorem dispatchLocalFalseEvent_le (hcal : Parameters.FullReservationCalibration c)
    (hprior : MemLp id 2 prior) (hm : ∫ z, ‖z‖^2 ∂prior ≤ (data.d : ℝ)) (a : C) (d : M) :
    (coarseSeedLaw schedule.common.J) (dispatchLocalFalseEvent schedule shift hx0 hx1 Cstar prior a d) ≤
      ENNReal.ofReal (dispatchFalseRate schedule) := by
  have hp := exactCoarsePrecorrectorHistoryFalseEvent_probability_le schedule shift hx0 hx1 Cstar a hcal
    (Measure.dirac d.value) prior hprior hm id measurable_id
  have hE := measurableSet_exactCoarsePrecorrectorHistoryFalseEvent schedule shift hx0 hx1 Cstar a prior id measurable_id
  rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hE] at hp
  simpa [dispatchFalseRate, dispatchLocalFalseEvent, dispatchAttemptFalse, dispatchLocalSeedRun,
    exactCoarsePrecorrectorHistoryFalseEvent, coarseHistoryFalseEvent, coarseHistoryRun,
    exactCoarsePrecorrectorProgram] using hp

theorem dispatchLocalFalseIndicator_integral (a : C) (d : M) :
    (∫⁻ gs : S, (if dispatchAttemptFalse schedule shift hx0 hx1 prior d.value (.coarse a
      (dispatchLocalSeedRun schedule shift hx0 hx1 Cstar (exactVarianceScore prior) a d gs).1)
      then (1 : ℝ≥0∞) else 0) ∂coarseSeedLaw schedule.common.J) =
        (coarseSeedLaw schedule.common.J) (dispatchLocalFalseEvent schedule shift hx0 hx1 Cstar prior a d) := by
  rw [← lintegral_indicator_one (μ := coarseSeedLaw schedule.common.J)
    (measurableSet_dispatchLocalFalseEvent schedule shift hx0 hx1 Cstar prior a d)]
  apply lintegral_congr_ae
  apply ae_of_all
  intro gs
  by_cases h : dispatchAttemptFalse schedule shift hx0 hx1 prior d.value (.coarse a
      (dispatchLocalSeedRun schedule shift hx0 hx1 Cstar (exactVarianceScore prior) a d gs).1)
  · simp [Set.indicator, dispatchLocalFalseEvent, h]
  · simp [Set.indicator, dispatchLocalFalseEvent, h]

end SqrtDiffusion.Algorithm
