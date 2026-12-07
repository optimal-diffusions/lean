import SqrtDiffusion.Algorithm.Execution.DispatchFalseHistory

/-! # Finite real expectations and event bounds with retained arbitrary histories -/
noncomputable section
namespace SqrtDiffusion.Algorithm
open MeasureTheory ProbabilityTheory Execution
open scoped ENNReal
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
variable (Cstar : ℝ) (N : ℕ)
variable (prior : Measure (ExactControllerValue data)) [IsProbabilityMeasure prior]
variable {H : Type*} [MeasurableSpace H]
variable (pending : List (ExactPotentialAddress schedule shift hx0 hx1))
variable (d : H → ExactControllerMemory schedule shift hx0 hx1) (hd : Measurable d)
variable (μ : Measure H) [IsFiniteMeasure μ]
variable (hr : ∀ᵐ h ∂μ, ∃ z, ExactControllerReachable schedule shift hx0 hx1 N z (.ready pending (d h)))
local notation "R" => DispatchFullRecord schedule shift hx0 hx1
local notation "A" => schedule.common.localAllowance
local notation "ν" => dispatchHistoryLaw schedule shift hx0 hx1 Cstar N (exactVarianceScore prior) pending d μ
local notation "B" => dispatchHistoryFalseCount schedule shift hx0 hx1 prior d
local notation "C" => (fun q : H × R => dispatchCoarseCount schedule shift hx0 hx1 (Prod.snd (Prod.fst (Prod.snd q))))
include hd hr

theorem dispatchHistory_counts_integrable :
    Integrable (fun q : H × R => (B q : ℝ)) ν ∧ Integrable (fun q : H × R => (C q : ℝ)) ν := by
  let := dispatchHistoryLaw_finite schedule shift hx0 hx1 Cstar N prior pending d hd μ
  have hc := dispatchHistory_coarseCount_le schedule shift hx0 hx1 Cstar N prior pending d hd μ hr
  have hb : ∀ᵐ q : H × R ∂ν, (B q : ℝ) ≤ (N : ℝ) / A := by
    filter_upwards [hc] with q hq
    exact le_trans (by exact_mod_cast dispatchFalseCount_le_coarseCount schedule shift hx0 hx1 prior (d q.1).value q.2.1.2) hq
  exact ⟨natCount_integrable _ _ (measurable_dispatchHistoryFalseCount schedule shift hx0 hx1 prior d hd) _ hb,
    natCount_integrable _ _ ((measurable_dispatchCoarseCount_record schedule shift hx0 hx1).comp measurable_snd) _ hc⟩

theorem dispatchHistory_coarseExpectation_le_mass :
    (∫⁻ q : H × R, (C q : ℝ≥0∞) ∂ν) ≤ ENNReal.ofReal ((N : ℝ) / A) * μ Set.univ := by
  have h := natCount_lintegral_le ν C ((N : ℝ) / A)
    (dispatchHistory_coarseCount_le schedule shift hx0 hx1 Cstar N prior pending d hd μ hr)
  rw [dispatchHistoryLaw_mass schedule shift hx0 hx1 Cstar N (exactVarianceScore prior)
    (measurable_exactVarianceScore prior) pending d hd] at h
  exact h

theorem dispatchHistory_countExpectations_ne_top :
    (∫⁻ q : H × R, (B q : ℝ≥0∞) ∂ν) ≠ ∞ ∧ (∫⁻ q : H × R, (C q : ℝ≥0∞) ∂ν) ≠ ∞ := by
  have hc := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ Set.univ))
    (dispatchHistory_coarseExpectation_le_mass schedule shift hx0 hx1 Cstar N prior pending d hd μ hr)
  refine ⟨ne_top_of_le_ne_top hc ?_, hc⟩
  apply lintegral_mono
  intro q
  change (dispatchFalseCount schedule shift hx0 hx1 prior (d q.1).value q.2.1.2 : ℝ≥0∞) ≤
    (dispatchCoarseCount schedule shift hx0 hx1 q.2.1.2 : ℝ≥0∞)
  exact_mod_cast dispatchFalseCount_le_coarseCount schedule shift hx0 hx1 prior (d q.1).value q.2.1.2

variable (hcal : Parameters.FullReservationCalibration c)
variable (hprior : MemLp id 2 prior) (hm : ∫ z, ‖z‖^2 ∂prior ≤ (data.d : ℝ))
include hcal hprior hm

theorem dispatchHistory_falseIntegral_le :
    (∫ q : H × R, (B q : ℝ) ∂ν) ≤ dispatchFalseRate schedule * ∫ q : H × R, (C q : ℝ) ∂ν :=
  natCount_integral_le_mul _ _ (measurable_dispatchHistoryFalseCount schedule shift hx0 hx1 prior d hd)
    _ ((measurable_dispatchCoarseCount_record schedule shift hx0 hx1).comp measurable_snd) _
    (dispatchFalseRate_pos schedule).le
    (dispatchHistory_countExpectations_ne_top schedule shift hx0 hx1 Cstar N prior pending d hd μ hr).2
    (dispatchHistory_falseExpectation_le schedule shift hx0 hx1 Cstar N prior hcal hprior hm pending d hd μ hr)

/-- No probability normalization is imposed on μ, and failure mass is retained. -/
theorem dispatchHistory_falseMeasure_le :
    ν {q : H × R | 0 < B q} ≤
      ENNReal.ofReal (dispatchFalseRate schedule) * ∫⁻ q : H × R, (C q : ℝ≥0∞) ∂ν :=
  (natCount_measure_pos_le_lintegral _ _ (measurable_dispatchHistoryFalseCount schedule shift hx0 hx1 prior d hd)).trans
    (dispatchHistory_falseExpectation_le schedule shift hx0 hx1 Cstar N prior hcal hprior hm pending d hd μ hr)

theorem dispatchHistory_falseMeasure_le_residual :
    ν {q : H × R | 0 < B q} ≤
      ENNReal.ofReal (dispatchFalseRate schedule) * ∫⁻ h, ENNReal.ofReal ((N - (d h).reserved) / A) ∂μ := by
  apply (dispatchHistory_falseMeasure_le schedule shift hx0 hx1 Cstar N prior pending d hd μ hr hcal hprior hm).trans
  have h := dispatchHistory_coarseExpectation_le schedule shift hx0 hx1 Cstar N prior pending d hd μ hr
  gcongr

theorem dispatchHistory_falseMeasure_le_mass :
    ν {q : H × R | 0 < B q} ≤
      ENNReal.ofReal (dispatchFalseRate schedule) * ENNReal.ofReal ((N : ℝ) / A) * μ Set.univ := by
  have h := dispatchHistory_coarseExpectation_le_mass schedule shift hx0 hx1 Cstar N prior pending d hd μ hr
  apply (dispatchHistory_falseMeasure_le schedule shift hx0 hx1 Cstar N prior pending d hd μ hr hcal hprior hm).trans
  rw [mul_assoc]
  gcongr

end SqrtDiffusion.Algorithm
