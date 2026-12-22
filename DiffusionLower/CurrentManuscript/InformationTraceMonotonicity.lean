import DiffusionLower.CurrentManuscript.InformationIncrement
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The averaged posterior trace obeys the source's exact scaled monotonicity. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Channel
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 500000

theorem information_scaled_trace_derivative (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) :
    HasDerivAt (fun t => exp (-2*t)*averagedCovarianceTrace μ t)
      (-2*exp (-2*u)*averagedCovarianceEnergy μ u) u := by
  have hT : HasDerivAt (averagedCovarianceTrace μ)
      (2*averagedCovarianceTrace μ u-2*averagedCovarianceEnergy μ u) u :=
    hasDerivAt_integral_trace_posteriorCovariance μ hμ u
  have hE : HasDerivAt (fun t : ℝ => exp (-2*t)) (-2*exp (-2*u)) u := by
    simpa only [id_eq,one_mul,mul_comm] using ((hasDerivAt_id u).const_mul (-2)).exp
  convert hE.mul hT using 1
  ring

theorem information_scaled_trace_antitone (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) :
    Antitone (fun t => exp (-2*t)*averagedCovarianceTrace μ t) := by
  apply antitone_of_deriv_nonpos (fun u => (information_scaled_trace_derivative μ hμ u).differentiableAt)
  intro u
  rw [(information_scaled_trace_derivative μ hμ u).deriv]
  have hE : 0≤averagedCovarianceEnergy μ u := integral_nonneg (covarianceEnergy_nonneg μ u)
  have hCoeff : -2*exp (-2*u)≤0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num) (exp_nonneg _)
  exact mul_nonpos_of_nonpos_of_nonneg hCoeff hE

theorem information_trace_lower_exponential (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {a b : ℝ} (hab : a≤b) :
    exp (2*(a-b))*averagedCovarianceTrace μ b≤averagedCovarianceTrace μ a := by
  calc
    _ = exp (2*a)*(exp (-2*b)*averagedCovarianceTrace μ b) := by
      rw [← mul_assoc,← exp_add]
      congr 2
      ring
    _ ≤ exp (2*a)*(exp (-2*a)*averagedCovarianceTrace μ a) :=
      mul_le_mul_of_nonneg_left (information_scaled_trace_antitone μ hμ hab) (exp_nonneg _)
    _ = _ := by rw [← mul_assoc,← exp_add]; simp

end DiffusionLower.CurrentManuscript
