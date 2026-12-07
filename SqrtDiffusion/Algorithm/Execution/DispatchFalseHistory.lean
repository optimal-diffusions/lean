import SqrtDiffusion.Algorithm.Execution.DispatchFalseBounds

/-! # Unnormalized finite-history expected false ledger bounds

The whole history stays in the law. Its current value may be arbitrary and dependent
on every retained history coordinate; only the new local seed has the proved fresh law.
-/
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
local notation "P" => ExactPotentialAddress schedule shift hx0 hx1
local notation "M" => ExactControllerMemory schedule shift hx0 hx1
local notation "R" => DispatchFullRecord schedule shift hx0 hx1
local notation "A" => schedule.common.localAllowance
local notation "K" => freshDispatchKernel schedule shift hx0 hx1 Cstar N (exactVarianceScore prior) (measurable_exactVarianceScore prior)

def dispatchHistoryFalseCount (d : H → M) (q : H × R) : ℕ :=
  dispatchFalseCount schedule shift hx0 hx1 prior (d q.1).value q.2.1.2

theorem measurable_dispatchHistoryFalseCount (d : H → M) (hd : Measurable d) :
    Measurable (dispatchHistoryFalseCount schedule shift hx0 hx1 prior d) := by
  unfold dispatchHistoryFalseCount
  simpa only [Function.comp_def] using (measurable_dispatchFalseCount schedule shift hx0 hx1 prior).comp
    (((measurable_dispatchMemory_value.comp hd).comp measurable_fst).prodMk
      (measurable_snd.comp (measurable_fst.comp measurable_snd)))

theorem dispatchHistoryLaw_finite (pending : List P) (d : H → M) (hd : Measurable d)
    (μ : Measure H) [IsFiniteMeasure μ] :
    IsFiniteMeasure (dispatchHistoryLaw schedule shift hx0 hx1 Cstar N (exactVarianceScore prior) pending d μ) := by
  constructor
  rw [dispatchHistoryLaw_mass schedule shift hx0 hx1 Cstar N (exactVarianceScore prior)
    (measurable_exactVarianceScore prior) pending d hd]
  exact measure_lt_top μ _

/-- Integrating the exact conditional count inequality does not normalize the history. -/
theorem dispatchHistory_falseExpectation_le (hcal : Parameters.FullReservationCalibration c)
    (hprior : MemLp id 2 prior) (hm : ∫ z, ‖z‖^2 ∂prior ≤ (data.d : ℝ))
    (pending : List P) (d : H → M) (hd : Measurable d) (μ : Measure H) [IsFiniteMeasure μ]
    (hr : ∀ᵐ h ∂μ, ∃ z, ExactControllerReachable schedule shift hx0 hx1 N z (.ready pending (d h))) :
    (∫⁻ q : H × R, (dispatchHistoryFalseCount schedule shift hx0 hx1 prior d q : ℝ≥0∞)
      ∂dispatchHistoryLaw schedule shift hx0 hx1 Cstar N (exactVarianceScore prior) pending d μ) ≤
      ENNReal.ofReal (dispatchFalseRate schedule) * ∫⁻ q : H × R,
        (dispatchCoarseCount schedule shift hx0 hx1 q.2.1.2 : ℝ≥0∞)
          ∂dispatchHistoryLaw schedule shift hx0 hx1 Cstar N (exactVarianceScore prior) pending d μ := by
  rw [dispatchHistoryLaw_eq_compProd schedule shift hx0 hx1 Cstar N (exactVarianceScore prior)
    (measurable_exactVarianceScore prior) pending d hd μ hr]
  have hB : Measurable (fun q : H × R => (dispatchHistoryFalseCount schedule shift hx0 hx1 prior d q : ℝ≥0∞)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp
      (measurable_dispatchHistoryFalseCount schedule shift hx0 hx1 prior d hd)
  have hC : Measurable (fun q : H × R => (dispatchCoarseCount schedule shift hx0 hx1 q.2.1.2 : ℝ≥0∞)) :=
    (measurable_dispatchCoarseIntegrand schedule shift hx0 hx1).comp measurable_snd
  rw [Measure.lintegral_compProd hB, Measure.lintegral_compProd hC,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro h
  exact freshDispatch_falseExpectation_le schedule shift hx0 hx1 Cstar N prior hcal hprior hm pending (d h)

/-- The exact residual reservation is integrated, before any uniform coarse estimate. -/
theorem dispatchHistory_coarseExpectation_le (pending : List P) (d : H → M) (hd : Measurable d)
    (μ : Measure H) [IsFiniteMeasure μ]
    (hr : ∀ᵐ h ∂μ, ∃ z, ExactControllerReachable schedule shift hx0 hx1 N z (.ready pending (d h))) :
    (∫⁻ q : H × R, (dispatchCoarseCount schedule shift hx0 hx1 q.2.1.2 : ℝ≥0∞)
      ∂dispatchHistoryLaw schedule shift hx0 hx1 Cstar N (exactVarianceScore prior) pending d μ) ≤
        ∫⁻ h, ENNReal.ofReal ((N - (d h).reserved) / A) ∂μ := by
  rw [dispatchHistoryLaw_eq_compProd schedule shift hx0 hx1 Cstar N (exactVarianceScore prior)
    (measurable_exactVarianceScore prior) pending d hd μ hr]
  have hC : Measurable (fun q : H × R => (dispatchCoarseCount schedule shift hx0 hx1 q.2.1.2 : ℝ≥0∞)) :=
    (measurable_dispatchCoarseIntegrand schedule shift hx0 hx1).comp measurable_snd
  rw [Measure.lintegral_compProd hC]
  apply lintegral_mono_ae
  filter_upwards [hr] with h hh
  obtain ⟨z, hz⟩ := hh
  exact freshDispatch_coarseExpectation_le schedule shift hx0 hx1 Cstar N prior pending (d h) z hz

/-- The full history law has a uniform finite cap, including on restricted/zero histories. -/
theorem dispatchHistory_coarseCount_le (pending : List P) (d : H → M) (hd : Measurable d)
    (μ : Measure H) [IsFiniteMeasure μ]
    (hr : ∀ᵐ h ∂μ, ∃ z, ExactControllerReachable schedule shift hx0 hx1 N z (.ready pending (d h))) :
    ∀ᵐ q : H × R ∂dispatchHistoryLaw schedule shift hx0 hx1 Cstar N (exactVarianceScore prior) pending d μ,
      (dispatchCoarseCount schedule shift hx0 hx1 q.2.1.2 : ℝ) ≤ (N : ℝ) / A := by
  rw [dispatchHistoryLaw_eq_compProd schedule shift hx0 hx1 Cstar N (exactVarianceScore prior)
    (measurable_exactVarianceScore prior) pending d hd μ hr]
  have hC : Measurable (fun q : H × R => (dispatchCoarseCount schedule shift hx0 hx1 q.2.1.2 : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      ((measurable_dispatchCoarseCount_record schedule shift hx0 hx1).comp measurable_snd)
  apply Measure.ae_compProd_of_ae_ae (measurableSet_le hC measurable_const)
  filter_upwards [hr] with h hh
  obtain ⟨z, hz⟩ := hh
  have hc := freshDispatchKernel_coarseCount_le schedule shift hx0 hx1 Cstar N (exactVarianceScore prior)
    (measurable_exactVarianceScore prior) pending (d h) z hz
  have h0 := (exactController_reservations schedule shift hx0 hx1 N z hz).2.1
  change 0 ≤ (d h).reserved at h0
  filter_upwards [hc] with r hrc
  exact hrc.trans ((div_le_div_iff_of_pos_right schedule.common.localAllowance_pos).mpr (sub_le_self _ h0))

end SqrtDiffusion.Algorithm
