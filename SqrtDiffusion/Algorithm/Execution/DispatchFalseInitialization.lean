import SqrtDiffusion.Algorithm.Execution.DispatchFalseHistoryBounds

/-! # False counts on the literal initialized full record

The starting value is recovered from the existing final memory, with no extra
copy added to the record. The input law remains arbitrary and may be unnormalized.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm
open MeasureTheory ProbabilityTheory Execution ScoreProgram
open scoped ENNReal
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
variable (Cstar : ℝ) (N : ℕ)
variable (prior : Measure (ExactControllerValue data)) [IsProbabilityMeasure prior]
local notation "E" => ExactControllerValue data
local notation "R" => DispatchFullRecord schedule shift hx0 hx1
local notation "S" => DispatchSeedTape schedule shift hx0 hx1
local notation "A" => schedule.common.localAllowance
local notation "K" => initialFreshDispatchKernel schedule shift hx0 hx1 Cstar N (exactVarianceScore prior) (measurable_exactVarianceScore prior)

theorem initialFreshDispatchKernel_recover (z : E) :
    ∀ᵐ r ∂K z, dispatchRecordInitialValue schedule shift hx0 hx1 r = z := by
  change ∀ᵐ r ∂freshDispatchKernel schedule shift hx0 hx1 Cstar N (exactVarianceScore prior)
    (measurable_exactVarianceScore prior) (exactControllerInitial schedule shift hx0 hx1 z).pending
    (exactControllerInitial schedule shift hx0 hx1 z).memory, _
  rw [← initialDispatchTape_eq_fresh schedule shift hx0 hx1 Cstar N (exactVarianceScore prior)
    (measurable_exactVarianceScore prior) z]
  have hr : Measurable (fun t : S => run (exactVarianceScore prior)
      (initialDispatchProgram schedule shift hx0 hx1 Cstar N t z)) := by
    simpa only [Function.comp_def, id_eq, initialDispatchRun] using
      (measurable_initialDispatchRun schedule shift hx0 hx1 Cstar N (exactVarianceScore prior)
        (measurable_exactVarianceScore prior)).comp (measurable_const.prodMk measurable_id)
  apply (ae_map_iff hr.aemeasurable ((measurable_dispatchRecordInitialValue schedule shift hx0 hx1).eq_const z).setOf).2
  exact ae_of_all _ fun t => initialDispatchRun_recover schedule shift hx0 hx1 Cstar N (exactVarianceScore prior) (z,t)

theorem measurable_dispatchRecordFalseIntegrand :
    Measurable (fun r : R => (dispatchRecordFalseCount schedule shift hx0 hx1 prior r : ℝ≥0∞)) :=
  (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp
    (measurable_dispatchRecordFalseCount schedule shift hx0 hx1 prior)

theorem initialDispatchLaw_falseCount_disintegration (ρ : Measure E) :
    (∫⁻ r : R, (dispatchRecordFalseCount schedule shift hx0 hx1 prior r : ℝ≥0∞)
      ∂initialDispatchLaw schedule shift hx0 hx1 Cstar N (exactVarianceScore prior) ρ) =
      ∫⁻ z, dispatchFalseExpectation schedule shift hx0 hx1 prior z (K z) ∂ρ := by
  rw [initialDispatchLaw_eq_fresh schedule shift hx0 hx1 Cstar N (exactVarianceScore prior)
    (measurable_exactVarianceScore prior), Measure.lintegral_bind (K).measurable.aemeasurable
      (measurable_dispatchRecordFalseIntegrand schedule shift hx0 hx1 prior).aemeasurable]
  apply lintegral_congr_ae
  apply ae_of_all
  intro z
  apply lintegral_congr_ae
  filter_upwards [initialFreshDispatchKernel_recover schedule shift hx0 hx1 Cstar N prior z] with r hr
  simp only [dispatchRecordFalseCount, hr]

theorem initialDispatchLaw_coarseCount_disintegration (ρ : Measure E) :
    dispatchCoarseExpectation schedule shift hx0 hx1
      (initialDispatchLaw schedule shift hx0 hx1 Cstar N (exactVarianceScore prior) ρ) =
      ∫⁻ z, dispatchCoarseExpectation schedule shift hx0 hx1 (K z) ∂ρ := by
  rw [dispatchCoarseExpectation, initialDispatchLaw_eq_fresh schedule shift hx0 hx1 Cstar N (exactVarianceScore prior)
    (measurable_exactVarianceScore prior), Measure.lintegral_bind (K).measurable.aemeasurable
      (measurable_dispatchCoarseIntegrand schedule shift hx0 hx1).aemeasurable]
  rfl

theorem initialDispatchLaw_falseExpectation_le (hcal : Parameters.FullReservationCalibration c)
    (hprior : MemLp id 2 prior) (hm : ∫ z, ‖z‖^2 ∂prior ≤ (data.d : ℝ)) (ρ : Measure E) :
    (∫⁻ r : R, (dispatchRecordFalseCount schedule shift hx0 hx1 prior r : ℝ≥0∞)
      ∂initialDispatchLaw schedule shift hx0 hx1 Cstar N (exactVarianceScore prior) ρ) ≤
      ENNReal.ofReal (dispatchFalseRate schedule) * dispatchCoarseExpectation schedule shift hx0 hx1
        (initialDispatchLaw schedule shift hx0 hx1 Cstar N (exactVarianceScore prior) ρ) := by
  rw [initialDispatchLaw_falseCount_disintegration, initialDispatchLaw_coarseCount_disintegration,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  exact freshDispatch_falseExpectation_le schedule shift hx0 hx1 Cstar N prior hcal hprior hm
    (exactControllerInitial schedule shift hx0 hx1 z).pending (exactControllerInitial schedule shift hx0 hx1 z).memory

/-- The actual ledger count, measured under the full law, has the source reservation cap. -/
theorem initialDispatchLaw_coarseCount_le (ρ : Measure E) :
    ∀ᵐ r : R ∂initialDispatchLaw schedule shift hx0 hx1 Cstar N (exactVarianceScore prior) ρ,
      (dispatchCoarseCount schedule shift hx0 hx1 r.1.2 : ℝ) ≤ (N : ℝ) / A := by
  have hc : Measurable (fun r : R => (dispatchCoarseCount schedule shift hx0 hx1 r.1.2 : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (measurable_dispatchCoarseCount_record schedule shift hx0 hx1)
  apply (ae_map_iff (measurable_initialDispatchRun schedule shift hx0 hx1 Cstar N (exactVarianceScore prior)
    (measurable_exactVarianceScore prior)).aemeasurable (measurableSet_le hc measurable_const)).2
  apply ae_of_all
  intro q
  have h := dispatchRun_coarseCount_le schedule shift hx0 hx1 Cstar N q.2 (exactVarianceScore prior)
    (exactControllerInitial schedule shift hx0 hx1 q.1).pending
    (exactControllerInitial schedule shift hx0 hx1 q.1).memory q.1 ⟨0, .nil _⟩
  simpa only [initialDispatchProgram, show (exactControllerInitial schedule shift hx0 hx1 q.1).memory.reserved = 0 from rfl, sub_zero] using h

end SqrtDiffusion.Algorithm
