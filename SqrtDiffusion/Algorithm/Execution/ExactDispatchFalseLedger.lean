import SqrtDiffusion.Algorithm.Execution.DispatchFalseInitializationBounds

/-! # Source-facing actual false-attempt ledger bounds

Constants are calibrated before arbitrary problem data. The event here is exactly
CP8's false classifier decision in a retained coarse attempt. It is not the full
source first-exception event, an accuracy certificate, or a corrected sampler law.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm
open MeasureTheory ProbabilityTheory Execution ScoreProgram
open scoped ENNReal

/-- The complete executed ledger is charged, including fine attempts and rejected payloads. -/
theorem dispatchRun_reservation_invoice {c : Parameters.Constants} {data : Parameters.ProblemData}
    (schedule : Parameters.ExactSchedule c data) (shift : ℝ) (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
    (Cstar : ℝ) (N : ℕ) (t : DispatchSeedTape schedule shift hx0 hx1)
    (score : ℝ → ExactControllerValue data → ExactControllerValue data)
    (pending : List (ExactPotentialAddress schedule shift hx0 hx1))
    (d : ExactControllerMemory schedule shift hx0 hx1) (z : ExactControllerValue data)
    (hstart : ExactControllerReachable schedule shift hx0 hx1 N z (.ready pending d)) :
    let r := run score (dispatchProgram schedule shift hx0 hx1 Cstar N t pending d)
    schedule.common.localAllowance * (r.1.2.length : ℝ) = r.1.state.memory.reserved - d.reserved ∧
      0 ≤ d.reserved ∧ d.reserved ≤ r.1.state.memory.reserved ∧ r.1.state.memory.reserved ≤ N ∧
      dispatchCoarseCount schedule shift hx0 hx1 r.1.2 ≤ r.1.2.length ∧
      (r.1.2.length : ℝ) ≤ (N - d.reserved) / schedule.common.localAllowance := by
  dsimp only
  have h := (dispatchTrace_of_replies schedule shift hx0 hx1 Cstar N t (run_replies score _)).count_invoice
    schedule shift hx0 hx1 Cstar N t z hstart
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, dispatchCoarseCount_le_length schedule shift hx0 hx1 _, ?_⟩
  apply (le_div_iff₀ schedule.common.localAllowance_pos).mpr
  nlinarith [h.1, h.2.2.2.1]

/-- A genuine fresh-retry law has the same false-attempt event bound as the actual tape run. -/
theorem initialFreshDispatch_falseProbability_le {c : Parameters.Constants} {data : Parameters.ProblemData}
    (schedule : Parameters.ExactSchedule c data) (shift : ℝ) (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
    (Cstar : ℝ) (N : ℕ) (prior : Measure (ExactControllerValue data)) [IsProbabilityMeasure prior]
    (hcal : Parameters.FullReservationCalibration c) (hprior : MemLp id 2 prior)
    (hm : ∫ z, ‖z‖^2 ∂prior ≤ (data.d : ℝ)) (ρ : Measure (ExactControllerValue data)) [IsProbabilityMeasure ρ] :
    (ρ.bind (initialFreshDispatchKernel schedule shift hx0 hx1 Cstar N (exactVarianceScore prior)
      (measurable_exactVarianceScore prior)))
      {r | 0 < dispatchRecordFalseCount schedule shift hx0 hx1 prior r} ≤
        min 1 (ENNReal.ofReal (dispatchFalseRate schedule * (N : ℝ) / schedule.common.localAllowance)) := by
  rw [← initialDispatchLaw_eq_fresh schedule shift hx0 hx1 Cstar N (exactVarianceScore prior)
    (measurable_exactVarianceScore prior)]
  exact initialDispatchLaw_falseProbability_le schedule shift hx0 hx1 Cstar N prior hcal hprior hm ρ

/-- A constants-before-data consumer at the source budget W, retaining the entire actual record. -/
theorem calibratedInitialDispatch_falseLedger (earlier : Parameters.Constants) (data : Parameters.ProblemData)
    (schedule : Parameters.ExactSchedule (Parameters.calibratePrecorrector earlier) data)
    (shift : ℝ) (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC) (Cstar : ℝ)
    (prior : Measure (ExactControllerValue data)) [IsProbabilityMeasure prior]
    (hprior : MemLp id 2 prior) (hm : ∫ z, ‖z‖^2 ∂prior ≤ (data.d : ℝ))
    (ρ : Measure (ExactControllerValue data)) [IsProbabilityMeasure ρ] :
    let ν := initialDispatchLaw schedule shift hx0 hx1 Cstar schedule.common.W (exactVarianceScore prior) ρ
    (∫⁻ r, (dispatchRecordFalseCount schedule shift hx0 hx1 prior r : ℝ≥0∞) ∂ν) ≤
        ENNReal.ofReal (dispatchFalseRate schedule) * dispatchCoarseExpectation schedule shift hx0 hx1 ν ∧
      ν {r | 0 < dispatchRecordFalseCount schedule shift hx0 hx1 prior r} ≤
        min 1 (ENNReal.ofReal (dispatchFalseRate schedule * (schedule.common.W : ℝ) / schedule.common.localAllowance)) ∧
      ∀ᵐ r ∂ν, r.1.1.isHandoff ∧ r.1.1.prepared ∧ r.2.length ≤ schedule.common.W ∧
        ∀ a, r.1.1.handoffAttempt = some a →
          ((exactGrid schedule shift hx0 hx1).intervalView a.address).left = schedule.common.uMin := by
  dsimp only
  have hc := Parameters.calibratePrecorrector_calibrated earlier
  exact ⟨initialDispatchLaw_falseExpectation_le schedule shift hx0 hx1 Cstar schedule.common.W prior hc.1 hprior hm ρ,
    initialDispatchLaw_falseProbability_le schedule shift hx0 hx1 Cstar schedule.common.W prior hc.1 hprior hm ρ,
    calibratedInitialDispatchLaw_support earlier data schedule shift hx0 hx1 Cstar (exactVarianceScore prior)
      (measurable_exactVarianceScore prior) ρ⟩

end SqrtDiffusion.Algorithm
