import SqrtDiffusion.Algorithm.Execution.DispatchFalseInitialization

/-! # Finite input mass and actual initialized false-attempt probabilities -/
noncomputable section
namespace SqrtDiffusion.Algorithm
open MeasureTheory ProbabilityTheory Execution
open scoped ENNReal
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
variable (Cstar : ℝ) (N : ℕ)
variable (prior : Measure (ExactControllerValue data)) [IsProbabilityMeasure prior]
local notation "E" => ExactControllerValue data
local notation "R" => DispatchFullRecord schedule shift hx0 hx1
local notation "A" => schedule.common.localAllowance
local notation "B" => dispatchRecordFalseCount schedule shift hx0 hx1 prior
local notation "C" => (fun r : R => dispatchCoarseCount schedule shift hx0 hx1 (Prod.snd (Prod.fst r)))
local notation "ν" => initialDispatchLaw schedule shift hx0 hx1 Cstar N (exactVarianceScore prior)

theorem initialDispatchLaw_mass (ρ : Measure E) : (ν ρ) Set.univ = ρ Set.univ := by
  have hf : Measurable (initialDispatchRun schedule shift hx0 hx1 Cstar N (exactVarianceScore prior)) :=
    measurable_initialDispatchRun schedule shift hx0 hx1 Cstar N (exactVarianceScore prior) (measurable_exactVarianceScore prior)
  rw [initialDispatchLaw, Measure.map_apply hf MeasurableSet.univ,
    Set.preimage_univ, Measure.prod_apply MeasurableSet.univ]
  simp

theorem initialDispatchLaw_finite (ρ : Measure E) [IsFiniteMeasure ρ] : IsFiniteMeasure (ν ρ) := by
  constructor
  rw [initialDispatchLaw_mass]
  exact measure_lt_top ρ _

theorem initialDispatchLaw_coarseExpectation_le (ρ : Measure E) :
    dispatchCoarseExpectation schedule shift hx0 hx1 (ν ρ) ≤ ENNReal.ofReal ((N : ℝ) / A) * ρ Set.univ := by
  have h := natCount_lintegral_le (ν ρ) C ((N : ℝ) / A)
    (initialDispatchLaw_coarseCount_le schedule shift hx0 hx1 Cstar N prior ρ)
  rw [initialDispatchLaw_mass] at h
  exact h

theorem initialDispatchLaw_counts_integrable (ρ : Measure E) [IsFiniteMeasure ρ] :
    Integrable (fun r : R => (B r : ℝ)) (ν ρ) ∧ Integrable (fun r : R => (C r : ℝ)) (ν ρ) := by
  let := initialDispatchLaw_finite schedule shift hx0 hx1 Cstar N prior ρ
  have hc := initialDispatchLaw_coarseCount_le schedule shift hx0 hx1 Cstar N prior ρ
  have hb : ∀ᵐ r : R ∂ν ρ, (B r : ℝ) ≤ (N : ℝ) / A := by
    filter_upwards [hc] with r hr
    have hbc : (B r : ℝ) ≤ (C r : ℝ) := by
      exact_mod_cast dispatchFalseCount_le_coarseCount schedule shift hx0 hx1 prior
        (dispatchRecordInitialValue schedule shift hx0 hx1 r) r.1.2
    exact hbc.trans hr
  exact ⟨natCount_integrable _ _ (measurable_dispatchRecordFalseCount schedule shift hx0 hx1 prior) _ hb,
    natCount_integrable _ _ (measurable_dispatchCoarseCount_record schedule shift hx0 hx1) _ hc⟩

theorem initialDispatchLaw_countExpectations_ne_top (ρ : Measure E) [IsFiniteMeasure ρ] :
    (∫⁻ r : R, (B r : ℝ≥0∞) ∂ν ρ) ≠ ∞ ∧ dispatchCoarseExpectation schedule shift hx0 hx1 (ν ρ) ≠ ∞ := by
  have hc := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ρ Set.univ))
    (initialDispatchLaw_coarseExpectation_le schedule shift hx0 hx1 Cstar N prior ρ)
  refine ⟨ne_top_of_le_ne_top hc ?_, hc⟩
  apply lintegral_mono
  intro r
  change (dispatchFalseCount schedule shift hx0 hx1 prior (dispatchRecordInitialValue schedule shift hx0 hx1 r) r.1.2 : ℝ≥0∞) ≤
    (dispatchCoarseCount schedule shift hx0 hx1 r.1.2 : ℝ≥0∞)
  exact_mod_cast dispatchFalseCount_le_coarseCount schedule shift hx0 hx1 prior
    (dispatchRecordInitialValue schedule shift hx0 hx1 r) r.1.2

variable (hcal : Parameters.FullReservationCalibration c)
variable (hprior : MemLp id 2 prior) (hm : ∫ z, ‖z‖^2 ∂prior ≤ (data.d : ℝ))
include hcal hprior hm

theorem initialDispatchLaw_falseIntegral_le (ρ : Measure E) [IsFiniteMeasure ρ] :
    (∫ r : R, (B r : ℝ) ∂ν ρ) ≤ dispatchFalseRate schedule * ∫ r : R, (C r : ℝ) ∂ν ρ :=
  natCount_integral_le_mul _ _ (measurable_dispatchRecordFalseCount schedule shift hx0 hx1 prior)
    _ (measurable_dispatchCoarseCount_record schedule shift hx0 hx1) _ (dispatchFalseRate_pos schedule).le
    (initialDispatchLaw_countExpectations_ne_top schedule shift hx0 hx1 Cstar N prior ρ).2
    (initialDispatchLaw_falseExpectation_le schedule shift hx0 hx1 Cstar N prior hcal hprior hm ρ)

theorem initialDispatchLaw_falseMeasure_le (ρ : Measure E) :
    (ν ρ) {r : R | 0 < B r} ≤ ENNReal.ofReal (dispatchFalseRate schedule) *
      dispatchCoarseExpectation schedule shift hx0 hx1 (ν ρ) :=
  (natCount_measure_pos_le_lintegral _ _ (measurable_dispatchRecordFalseCount schedule shift hx0 hx1 prior)).trans
    (initialDispatchLaw_falseExpectation_le schedule shift hx0 hx1 Cstar N prior hcal hprior hm ρ)

theorem initialDispatchLaw_falseMeasure_le_mass (ρ : Measure E) :
    (ν ρ) {r : R | 0 < B r} ≤
      ENNReal.ofReal (dispatchFalseRate schedule) * ENNReal.ofReal ((N : ℝ) / A) * ρ Set.univ := by
  apply (initialDispatchLaw_falseMeasure_le schedule shift hx0 hx1 Cstar N prior hcal hprior hm ρ).trans
  have hc := initialDispatchLaw_coarseExpectation_le schedule shift hx0 hx1 Cstar N prior ρ
  rw [mul_assoc]
  gcongr

theorem initialDispatchLaw_falseProbability_le (ρ : Measure E) [IsProbabilityMeasure ρ] :
    (ν ρ) {r : R | 0 < B r} ≤
      min 1 (ENNReal.ofReal (dispatchFalseRate schedule * (N : ℝ) / A)) := by
  let := initialDispatchLaw_probability schedule shift hx0 hx1 Cstar N (exactVarianceScore prior)
    (measurable_exactVarianceScore prior) ρ
  apply le_min prob_le_one
  have h := initialDispatchLaw_falseMeasure_le_mass schedule shift hx0 hx1 Cstar N prior hcal hprior hm ρ
  rw [measure_univ, mul_one, ← ENNReal.ofReal_mul (dispatchFalseRate_pos schedule).le, ← mul_div_assoc] at h
  exact h

end SqrtDiffusion.Algorithm
