import SqrtDiffusion.Algorithm.Execution.DispatchCountRecurrence

/-! # Expected false attempts versus actually executed coarse attempts

Induction follows the actual false-flag continuation, retaining its charged retry.
The local estimate is uniform in the current value; no current-value law is assumed.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm
open MeasureTheory ProbabilityTheory Execution ScoreProgram ShiftedGrid
open scoped ENNReal Classical
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
variable (Cstar : ℝ) (N : ℕ)
variable (prior : Measure (ExactControllerValue data)) [IsProbabilityMeasure prior]
variable (hcal : Parameters.FullReservationCalibration c)
variable (hprior : MemLp id 2 prior) (hm : ∫ z, ‖z‖^2 ∂prior ≤ (data.d : ℝ))
local notation "g" => exactGrid schedule shift hx0 hx1
local notation "P" => ExactPotentialAddress schedule shift hx0 hx1
local notation "M" => ExactControllerMemory schedule shift hx0 hx1
local notation "A" => schedule.common.localAllowance
local notation "β" => ENNReal.ofReal (dispatchFalseRate schedule)
local notation "K" => freshDispatchKernel schedule shift hx0 hx1 Cstar N (exactVarianceScore prior) (measurable_exactVarianceScore prior)

include hcal hprior hm in
/-- The central adaptive ledger estimate, even for arbitrary current memory. -/
theorem freshDispatch_falseExpectation_le (pending : List P) (d : M) :
    dispatchFalseExpectation schedule shift hx0 hx1 prior d.value (K pending d) ≤
      β * dispatchCoarseExpectation schedule shift hx0 hx1 (K pending d) := by
  generalize he : (g).frontierWeight pending = k
  induction k using Nat.strong_induction_on generalizing pending d with
  | h k ih =>
    cases pending with
    | nil =>
      rw [freshDispatchKernel, Kernel.deterministic_apply, dispatchFalseExpectation_dirac,
        dispatchCoarseExpectation_dirac]
      simp only [dispatchFalseCount_nil, dispatchCoarseCount_nil, Nat.cast_zero, mul_zero, le_refl]
    | cons v vs =>
      by_cases hb : (N : ℝ) < d.reserved + A
      · rw [freshDispatchKernel, Kernel.piecewise_apply]
        simp only [Set.mem_ofPred_eq, hb, ite_true, Kernel.deterministic_apply]
        rw [dispatchFalseExpectation_dirac, dispatchCoarseExpectation_dirac]
        simp only [dispatchFalseCount_nil, dispatchCoarseCount_nil, Nat.cast_zero, mul_zero, le_refl]
      · by_cases hc : schedule.hF < ((g).intervalView v).length
        · let a := (g).testedCoarse schedule.hF_pos (by decide : 1 ≤ 3) v hc
          have hincl : (g).coarseInclusion a = v := testedCoarse_inclusion _ _ _ _ _
          let pending' := (g).coarseLeft a :: (g).coarseRight a :: vs
          let d' := (d.reserve ((g).coarseInclusion a) A).reject a
          have hlt := (g).frontierWeight_reject_lt a vs
          rw [hincl, he] at hlt
          have hrec := ih _ hlt pending' d' rfl
          have hv : d'.value = d.value := rfl
          rw [hv] at hrec
          rw [freshDispatchKernel, Kernel.piecewise_apply]
          simp only [Set.mem_ofPred_eq, hb, ite_false, hc, dite_true]
          change dispatchFalseExpectation schedule shift hx0 hx1 prior d.value
              (freshCoarseStepKernel schedule shift hx0 hx1 Cstar (exactVarianceScore prior) a vs (K pending') d) ≤ _
          rw [freshCoarse_falseExpectation, freshCoarse_coarseExpectation]
          calc
            _ ≤ β + dispatchLocalRejectProbability schedule shift hx0 hx1 Cstar prior a d *
                (β * dispatchCoarseExpectation schedule shift hx0 hx1 (K pending' d')) :=
              add_le_add (dispatchLocalFalseEvent_le schedule shift hx0 hx1 Cstar prior hcal hprior hm a d)
                (by gcongr)
            _ = _ := by simp only [mul_add, mul_one]; ac_rfl
        · rw [freshDispatchKernel, Kernel.piecewise_apply]
          simp only [Set.mem_ofPred_eq, hb, ite_false, hc, dite_false, freshFineKernel,
            Kernel.deterministic_apply]
          rw [dispatchFalseExpectation_dirac, dispatchCoarseExpectation_dirac]
          change (dispatchFalseCount schedule shift hx0 hx1 prior d.value [.fine _ _] : ℝ≥0∞) ≤
            β * (dispatchCoarseCount schedule shift hx0 hx1 [.fine _ _] : ℝ≥0∞)
          simp [dispatchFalseCount_cons, dispatchCoarseCount_cons, dispatchAttemptFalse, dispatchAttemptCoarse]

include hcal hprior hm in
/-- The same estimate for the actual full address-tape execution at a reached state. -/
theorem dispatchTape_falseExpectation_le (pending : List P) (d : M) (z : ExactControllerValue data)
    (hstart : ExactControllerReachable schedule shift hx0 hx1 N z (.ready pending d)) :
    dispatchFalseExpectation schedule shift hx0 hx1 prior d.value
      ((dispatchTapeLaw schedule shift hx0 hx1).map (fun t => run (exactVarianceScore prior)
        (dispatchProgram schedule shift hx0 hx1 Cstar N t pending d))) ≤
      β * dispatchCoarseExpectation schedule shift hx0 hx1
        ((dispatchTapeLaw schedule shift hx0 hx1).map (fun t => run (exactVarianceScore prior)
          (dispatchProgram schedule shift hx0 hx1 Cstar N t pending d))) := by
  rw [dispatchTape_eq_fresh schedule shift hx0 hx1 Cstar N (exactVarianceScore prior)
    (measurable_exactVarianceScore prior) pending d z hstart]
  exact freshDispatch_falseExpectation_le schedule shift hx0 hx1 Cstar N prior hcal hprior hm pending d

end SqrtDiffusion.Algorithm
