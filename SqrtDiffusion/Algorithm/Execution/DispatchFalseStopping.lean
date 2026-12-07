import SqrtDiffusion.Algorithm.Execution.ExactDispatchFalseLedger

/-! # Exact zero-count stopping below one funded attempt -/
noncomputable section
namespace SqrtDiffusion.Algorithm
open MeasureTheory ProbabilityTheory Execution ScoreProgram
open scoped ENNReal
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
variable (Cstar : ℝ) (N : ℕ)
local notation "P" => ExactPotentialAddress schedule shift hx0 hx1
local notation "M" => ExactControllerMemory schedule shift hx0 hx1
local notation "R" => DispatchFullRecord schedule shift hx0 hx1
local notation "A" => schedule.common.localAllowance

/-- Empty completion and nonempty budget refusal both make literally no attempt or raw query. -/
theorem dispatchRun_noAllowance (score : ℝ → ExactControllerValue data → ExactControllerValue data)
    (t : DispatchSeedTape schedule shift hx0 hx1) (pending : List P) (d : M)
    (hb : (N : ℝ) < d.reserved + A) :
    (run score (dispatchProgram schedule shift hx0 hx1 Cstar N t pending d)).1.2 = [] ∧
      (run score (dispatchProgram schedule shift hx0 hx1 Cstar N t pending d)).2 = [] := by
  cases pending with
  | nil => simp only [dispatchProgram, run, and_self]
  | cons v vs => rw [dispatchProgram]; simp only [hb, ite_true, run, and_self]

theorem dispatchRun_belowAllowance (score : ℝ → ExactControllerValue data → ExactControllerValue data)
    (t : DispatchSeedTape schedule shift hx0 hx1) (pending : List P) (d : M) (z : ExactControllerValue data)
    (hstart : ExactControllerReachable schedule shift hx0 hx1 N z (.ready pending d)) (hN : (N : ℝ) < A) :
    (run score (dispatchProgram schedule shift hx0 hx1 Cstar N t pending d)).1.2 = [] ∧
      (run score (dispatchProgram schedule shift hx0 hx1 Cstar N t pending d)).2 = [] := by
  have h0 := (exactController_reservations schedule shift hx0 hx1 N z hstart).2.1
  change 0 ≤ d.reserved at h0
  exact dispatchRun_noAllowance schedule shift hx0 hx1 Cstar N score t pending d (by linarith)

theorem initialDispatchLaw_belowAllowance (prior : Measure (ExactControllerValue data)) [IsProbabilityMeasure prior]
    (ρ : Measure (ExactControllerValue data)) (hN : (N : ℝ) < A) :
    (∫⁻ r : R, (dispatchRecordFalseCount schedule shift hx0 hx1 prior r : ℝ≥0∞)
      ∂initialDispatchLaw schedule shift hx0 hx1 Cstar N (exactVarianceScore prior) ρ) = 0 ∧
    dispatchCoarseExpectation schedule shift hx0 hx1
      (initialDispatchLaw schedule shift hx0 hx1 Cstar N (exactVarianceScore prior) ρ) = 0 ∧
    initialDispatchLaw schedule shift hx0 hx1 Cstar N (exactVarianceScore prior) ρ
      {r : R | 0 < dispatchRecordFalseCount schedule shift hx0 hx1 prior r} = 0 := by
  have hr (q : ExactControllerValue data × DispatchSeedTape schedule shift hx0 hx1) :
      (initialDispatchRun schedule shift hx0 hx1 Cstar N (exactVarianceScore prior) q).1.2 = [] :=
    (dispatchRun_belowAllowance schedule shift hx0 hx1 Cstar N (exactVarianceScore prior) q.2
      (exactControllerInitial schedule shift hx0 hx1 q.1).pending
      (exactControllerInitial schedule shift hx0 hx1 q.1).memory q.1 ⟨0, .nil _⟩ hN).1
  have hf : Measurable (initialDispatchRun schedule shift hx0 hx1 Cstar N (exactVarianceScore prior)) :=
    measurable_initialDispatchRun schedule shift hx0 hx1 Cstar N (exactVarianceScore prior) (measurable_exactVarianceScore prior)
  have hB : (∫⁻ r : R, (dispatchRecordFalseCount schedule shift hx0 hx1 prior r : ℝ≥0∞)
      ∂initialDispatchLaw schedule shift hx0 hx1 Cstar N (exactVarianceScore prior) ρ) = 0 := by
    rw [initialDispatchLaw, lintegral_map (measurable_dispatchRecordFalseIntegrand schedule shift hx0 hx1 prior) hf]
    simp only [dispatchRecordFalseCount, hr, dispatchFalseCount_nil, Nat.cast_zero, lintegral_zero]
  have hC : dispatchCoarseExpectation schedule shift hx0 hx1
      (initialDispatchLaw schedule shift hx0 hx1 Cstar N (exactVarianceScore prior) ρ) = 0 := by
    rw [dispatchCoarseExpectation, initialDispatchLaw, lintegral_map (measurable_dispatchCoarseIntegrand schedule shift hx0 hx1) hf]
    simp only [hr, dispatchCoarseCount_nil, Nat.cast_zero, lintegral_zero]
  refine ⟨hB, hC, le_antisymm ?_ bot_le⟩
  have hp := natCount_measure_pos_le_lintegral
    (initialDispatchLaw schedule shift hx0 hx1 Cstar N (exactVarianceScore prior) ρ)
    (dispatchRecordFalseCount schedule shift hx0 hx1 prior)
    (measurable_dispatchRecordFalseCount schedule shift hx0 hx1 prior)
  rw [hB] at hp
  exact hp

end SqrtDiffusion.Algorithm
