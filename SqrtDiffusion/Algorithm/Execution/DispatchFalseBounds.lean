import SqrtDiffusion.Algorithm.Execution.DispatchExpectedFalse
import SqrtDiffusion.Algorithm.Execution.NatCountMeasureBounds

/-! # Reservation-based finiteness, ordinary expectations, and false-count probability -/
noncomputable section
namespace SqrtDiffusion.Algorithm
open MeasureTheory ProbabilityTheory Execution
open scoped ENNReal
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
variable (Cstar : ℝ) (N : ℕ)
variable (prior : Measure (ExactControllerValue data)) [IsProbabilityMeasure prior]
local notation "P" => ExactPotentialAddress schedule shift hx0 hx1
local notation "M" => ExactControllerMemory schedule shift hx0 hx1
local notation "R" => DispatchFullRecord schedule shift hx0 hx1
local notation "A" => schedule.common.localAllowance
local notation "K" => freshDispatchKernel schedule shift hx0 hx1 Cstar N (exactVarianceScore prior) (measurable_exactVarianceScore prior)

theorem measurable_dispatchFalseCount_record (z : ExactControllerValue data) :
    Measurable (fun r : R => dispatchFalseCount schedule shift hx0 hx1 prior z r.1.2) := by
  simpa only [Function.comp_def] using (measurable_dispatchFalseCount schedule shift hx0 hx1 prior).comp
    (measurable_const.prodMk (measurable_snd.comp measurable_fst))

theorem measurable_dispatchCoarseCount_record :
    Measurable (fun r : R => dispatchCoarseCount schedule shift hx0 hx1 r.1.2) :=
  (measurable_dispatchCoarseCount schedule shift hx0 hx1).comp (measurable_snd.comp measurable_fst)

theorem freshDispatch_coarseExpectation_le (pending : List P) (d : M) (z : ExactControllerValue data)
    (hstart : ExactControllerReachable schedule shift hx0 hx1 N z (.ready pending d)) :
    dispatchCoarseExpectation schedule shift hx0 hx1 (K pending d) ≤ ENNReal.ofReal ((N - d.reserved) / A) := by
  have h := natCount_lintegral_le (K pending d) (fun r : R => dispatchCoarseCount schedule shift hx0 hx1 r.1.2)
    ((N - d.reserved) / A) (freshDispatchKernel_coarseCount_le schedule shift hx0 hx1 Cstar N
      (exactVarianceScore prior) (measurable_exactVarianceScore prior) pending d z hstart)
  unfold dispatchCoarseExpectation
  simpa only [measure_univ, mul_one] using h

theorem freshDispatch_count_integrable (pending : List P) (d : M) (z : ExactControllerValue data)
    (hstart : ExactControllerReachable schedule shift hx0 hx1 N z (.ready pending d)) :
    Integrable (fun r : R => (dispatchFalseCount schedule shift hx0 hx1 prior d.value r.1.2 : ℝ)) (K pending d) ∧
      Integrable (fun r : R => (dispatchCoarseCount schedule shift hx0 hx1 r.1.2 : ℝ)) (K pending d) := by
  have hC := freshDispatchKernel_coarseCount_le schedule shift hx0 hx1 Cstar N
    (exactVarianceScore prior) (measurable_exactVarianceScore prior) pending d z hstart
  have hB : ∀ᵐ r ∂K pending d,
      (dispatchFalseCount schedule shift hx0 hx1 prior d.value r.1.2 : ℝ) ≤ (N - d.reserved) / A := by
    filter_upwards [hC] with r hr
    exact le_trans (by exact_mod_cast dispatchFalseCount_le_coarseCount schedule shift hx0 hx1 prior d.value r.1.2) hr
  exact ⟨natCount_integrable _ _ (measurable_dispatchFalseCount_record schedule shift hx0 hx1 prior d.value) _ hB,
    natCount_integrable _ _ (measurable_dispatchCoarseCount_record schedule shift hx0 hx1) _ hC⟩

theorem freshDispatch_countExpectations_ne_top (pending : List P) (d : M) (z : ExactControllerValue data)
    (hstart : ExactControllerReachable schedule shift hx0 hx1 N z (.ready pending d)) :
    dispatchFalseExpectation schedule shift hx0 hx1 prior d.value (K pending d) ≠ ∞ ∧
      dispatchCoarseExpectation schedule shift hx0 hx1 (K pending d) ≠ ∞ := by
  have hC := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (freshDispatch_coarseExpectation_le schedule shift hx0 hx1 Cstar N prior pending d z hstart)
  refine ⟨ne_top_of_le_ne_top hC ?_, hC⟩
  apply lintegral_mono
  intro r
  change (dispatchFalseCount schedule shift hx0 hx1 prior d.value r.1.2 : ℝ≥0∞) ≤
    (dispatchCoarseCount schedule shift hx0 hx1 r.1.2 : ℝ≥0∞)
  exact_mod_cast dispatchFalseCount_le_coarseCount schedule shift hx0 hx1 prior d.value r.1.2

variable (hcal : Parameters.FullReservationCalibration c)
variable (hprior : MemLp id 2 prior) (hm : ∫ z, ‖z‖^2 ∂prior ≤ (data.d : ℝ))
include hcal hprior hm

theorem freshDispatch_falseIntegral_le (pending : List P) (d : M) (z : ExactControllerValue data)
    (hstart : ExactControllerReachable schedule shift hx0 hx1 N z (.ready pending d)) :
    (∫ r : R, (dispatchFalseCount schedule shift hx0 hx1 prior d.value r.1.2 : ℝ) ∂K pending d) ≤
      dispatchFalseRate schedule * ∫ r : R, (dispatchCoarseCount schedule shift hx0 hx1 r.1.2 : ℝ) ∂K pending d :=
  natCount_integral_le_mul _ _ (measurable_dispatchFalseCount_record schedule shift hx0 hx1 prior d.value)
    _ (measurable_dispatchCoarseCount_record schedule shift hx0 hx1) _ (dispatchFalseRate_pos schedule).le
    (freshDispatch_countExpectations_ne_top schedule shift hx0 hx1 Cstar N prior pending d z hstart).2
    (freshDispatch_falseExpectation_le schedule shift hx0 hx1 Cstar N prior hcal hprior hm pending d)

/-- This is a union over the actually retained bad attempts, not over potential addresses. -/
theorem freshDispatch_falseProbability_le (pending : List P) (d : M) :
    (K pending d) {r : R | 0 < dispatchFalseCount schedule shift hx0 hx1 prior d.value r.1.2} ≤
      ENNReal.ofReal (dispatchFalseRate schedule) * dispatchCoarseExpectation schedule shift hx0 hx1 (K pending d) :=
  (natCount_measure_pos_le_lintegral _ _ (measurable_dispatchFalseCount_record schedule shift hx0 hx1 prior d.value)).trans
    (freshDispatch_falseExpectation_le schedule shift hx0 hx1 Cstar N prior hcal hprior hm pending d)

theorem freshDispatch_falseProbability_le_cap (pending : List P) (d : M) (z : ExactControllerValue data)
    (hstart : ExactControllerReachable schedule shift hx0 hx1 N z (.ready pending d)) :
    (K pending d) {r : R | 0 < dispatchFalseCount schedule shift hx0 hx1 prior d.value r.1.2} ≤
      min 1 (ENNReal.ofReal (dispatchFalseRate schedule) * ENNReal.ofReal ((N - d.reserved) / A)) := by
  apply le_min (prob_le_one)
  apply (freshDispatch_falseProbability_le schedule shift hx0 hx1 Cstar N prior hcal hprior hm pending d).trans
  have hC := freshDispatch_coarseExpectation_le schedule shift hx0 hx1 Cstar N prior pending d z hstart
  gcongr

end SqrtDiffusion.Algorithm
