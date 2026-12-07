import SqrtDiffusion.Channel.PolynomialDifferentiation
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # A genuine prior-moment half-mass ball for reverse-drift growth -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory
open scoped ENNReal
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def priorGrowthRadius (D : ℝ) : ℝ := Real.sqrt (2*(D+1))
def signalGrowthRadius (U D : ℝ) : ℝ := Real.exp U * priorGrowthRadius D

theorem priorGrowthRadius_pos {D : ℝ} (hD : 0 ≤ D) : 0 < priorGrowthRadius D := by
  unfold priorGrowthRadius
  positivity

theorem signalGrowthRadius_pos (U : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    0 < signalGrowthRadius U D := mul_pos (Real.exp_pos U) (priorGrowthRadius_pos hD)

variable (prior : Measure (EuclideanSpace ℝ ι)) {D : ℝ}
variable (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)

include hm in
theorem integrable_prior_norm_sq : Integrable (fun x : E => ‖x‖^2) prior := by
  apply (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable
    (measurable_id.norm.pow_const 2).aestronglyMeasurable
    (ae_of_all prior (fun x => sq_nonneg ‖x‖))).1
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm

include hm in
theorem prior_norm_sq_integral_le (hD : 0 ≤ D) : (∫ x, ‖x‖^2 ∂prior) ≤ D := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all prior (fun x => sq_nonneg ‖x‖))
    (measurable_id.norm.pow_const 2).aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq (ENNReal.toReal_ofReal hD)

variable [IsProbabilityMeasure prior]

include hm in
theorem priorGrowthRadius_half_mass (hD : 0 ≤ D) :
    1/2 ≤ prior.real {x : E | ‖x‖ ≤ priorGrowthRadius D} := by
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all prior (fun x : E => sq_nonneg ‖x‖)) (integrable_prior_norm_sq prior hm) (2*(D+1))
  have hmean := prior_norm_sq_integral_le prior hm hD
  have htail : prior.real {x : E | 2*(D+1) ≤ ‖x‖^2} ≤ 1/2 := by
    nlinarith [measureReal_nonneg (μ := prior) (s := {x : E | 2*(D+1) ≤ ‖x‖^2})]
  have hr : priorGrowthRadius D ^ 2 = 2*(D+1) := Real.sq_sqrt (by positivity)
  have hsub : {x : E | ‖x‖ ≤ priorGrowthRadius D}ᶜ ⊆ {x : E | 2*(D+1) ≤ ‖x‖^2} := by
    intro x hx
    have hx' : priorGrowthRadius D < ‖x‖ := lt_of_not_ge hx
    have hp := (priorGrowthRadius_pos hD).le
    dsimp only [Set.mem_ofPred_eq]
    nlinarith
  have hbad := (measureReal_mono hsub).trans htail
  rw [probReal_compl_eq_one_sub (measurableSet_le measurable_norm measurable_const)] at hbad
  linarith

omit [IsProbabilityMeasure prior] hm in
theorem norm_signal_le_growthRadius (U : ℝ) {u : ℝ} (hu : u ≤ U)
    {x : E} (hx : ‖x‖ ≤ priorGrowthRadius D) :
    ‖Real.exp u • x‖ ≤ signalGrowthRadius U D := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos u)]
  exact mul_le_mul (Real.exp_le_exp.mpr hu) hx (norm_nonneg x) (Real.exp_pos U).le

end SqrtDiffusion.Diffusion
