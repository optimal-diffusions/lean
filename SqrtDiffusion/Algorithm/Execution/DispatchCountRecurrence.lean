import SqrtDiffusion.Algorithm.Execution.DispatchRejectProbability

/-! # Exact count recurrences for genuine prepared/rejected coarse execution

No independence is assumed between the current false decision and current rejection.
-/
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
local notation "R" => DispatchFullRecord schedule shift hx0 hx1
local notation "P" => ExactPotentialAddress schedule shift hx0 hx1
local notation "g" => exactGrid schedule shift hx0 hx1
local notation "A" => schedule.common.localAllowance

/-- The current actual packet counts even when it prepared successfully. -/
theorem freshCoarse_falseExpectation (a : C) (vs : List P) (next : Kernel M R)
    [IsMarkovKernel next] (d : M) :
    dispatchFalseExpectation schedule shift hx0 hx1 prior d.value
      (freshCoarseStepKernel schedule shift hx0 hx1 Cstar (exactVarianceScore prior) a vs next d) =
        (coarseSeedLaw schedule.common.J) (dispatchLocalFalseEvent schedule shift hx0 hx1 Cstar prior a d) +
          dispatchLocalRejectProbability schedule shift hx0 hx1 Cstar prior a d *
            dispatchFalseExpectation schedule shift hx0 hx1 prior d.value
              (next ((d.reserve ((g).coarseInclusion a) A).reject a)) := by
  let ν := next ((d.reserve ((g).coarseInclusion a) A).reject a)
  have hν : IsProbabilityMeasure ν := inferInstance
  have hκ := measurable_dispatchConditionalLaw schedule shift hx0 hx1 Cstar prior a vs next d
  rw [dispatchFalseExpectation, freshCoarseStepKernel_apply schedule shift hx0 hx1 Cstar
    (exactVarianceScore prior) (measurable_exactVarianceScore prior),
    Measure.lintegral_bind hκ.aemeasurable
      (measurable_dispatchFalseIntegrand schedule shift hx0 hx1 prior d.value).aemeasurable]
  calc
    _ = ∫⁻ gs : S,
        (if dispatchAttemptFalse schedule shift hx0 hx1 prior d.value (.coarse a
          (dispatchLocalSeedRun schedule shift hx0 hx1 Cstar (exactVarianceScore prior) a d gs).1) then 1 else 0) +
        (if (dispatchLocalSeedRun schedule shift hx0 hx1 Cstar (exactVarianceScore prior) a d gs).1.2.2.1 = true then 0
          else dispatchFalseExpectation schedule shift hx0 hx1 prior d.value ν) ∂coarseSeedLaw schedule.common.J := by
      apply lintegral_congr_ae
      apply ae_of_all
      intro gs
      by_cases hp : (dispatchLocalSeedRun schedule shift hx0 hx1 Cstar (exactVarianceScore prior) a d gs).1.2.2.1 = true
      · simp only [hp, ite_true, add_zero]
        exact dispatchFalseExpectation_ready schedule shift hx0 hx1 prior d.value a vs d _
      · simp only [hp]
        exact dispatchFalseExpectation_prepend schedule shift hx0 hx1 prior d.value a _ ν
    _ = _ := by
      have hI : Measurable (fun gs : S => if dispatchAttemptFalse schedule shift hx0 hx1 prior d.value (.coarse a
          (dispatchLocalSeedRun schedule shift hx0 hx1 Cstar (exactVarianceScore prior) a d gs).1) then (1 : ℝ≥0∞) else 0) :=
        measurable_const.ite (measurableSet_dispatchLocalFalseEvent schedule shift hx0 hx1 Cstar prior a d) measurable_const
      rw [lintegral_add_left hI, dispatchLocalFalseIndicator_integral, dispatchRejectIndicator_integral]

/-- One executed coarse attempt plus the actually rejected continuation count. -/
theorem freshCoarse_coarseExpectation (a : C) (vs : List P) (next : Kernel M R)
    [IsMarkovKernel next] (d : M) :
    dispatchCoarseExpectation schedule shift hx0 hx1
      (freshCoarseStepKernel schedule shift hx0 hx1 Cstar (exactVarianceScore prior) a vs next d) =
        1 + dispatchLocalRejectProbability schedule shift hx0 hx1 Cstar prior a d *
          dispatchCoarseExpectation schedule shift hx0 hx1
            (next ((d.reserve ((g).coarseInclusion a) A).reject a)) := by
  let ν := next ((d.reserve ((g).coarseInclusion a) A).reject a)
  have hν : IsProbabilityMeasure ν := inferInstance
  have hκ := measurable_dispatchConditionalLaw schedule shift hx0 hx1 Cstar prior a vs next d
  rw [dispatchCoarseExpectation, freshCoarseStepKernel_apply schedule shift hx0 hx1 Cstar
    (exactVarianceScore prior) (measurable_exactVarianceScore prior),
    Measure.lintegral_bind hκ.aemeasurable
      (measurable_dispatchCoarseIntegrand schedule shift hx0 hx1).aemeasurable]
  calc
    _ = ∫⁻ gs : S, 1 +
        (if (dispatchLocalSeedRun schedule shift hx0 hx1 Cstar (exactVarianceScore prior) a d gs).1.2.2.1 = true then 0
          else dispatchCoarseExpectation schedule shift hx0 hx1 ν) ∂coarseSeedLaw schedule.common.J := by
      apply lintegral_congr_ae
      apply ae_of_all
      intro gs
      by_cases hp : (dispatchLocalSeedRun schedule shift hx0 hx1 Cstar (exactVarianceScore prior) a d gs).1.2.2.1 = true
      · simp only [hp, ite_true, add_zero]
        exact dispatchCoarseExpectation_ready schedule shift hx0 hx1 a vs d _
      · simp only [hp]
        exact dispatchCoarseExpectation_prepend schedule shift hx0 hx1 a _ ν
    _ = _ := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        dispatchRejectIndicator_integral]

end SqrtDiffusion.Algorithm
