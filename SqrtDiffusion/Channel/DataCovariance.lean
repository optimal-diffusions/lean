import SqrtDiffusion.Channel.AllMoments
import SqrtDiffusion.Channel.MomentDomination
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
noncomputable def dataPosteriorCovariance (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) (z : E) : E →L[ℝ] E :=
  InnerProductSpace.continuousLinearMapOfBilin (covarianceBilin (posterior μ u z))
lemma posteriorCovariance_eq_scaled_dataCovariance (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) : posteriorCovariance μ u z = (Real.exp u)^2 • dataPosteriorCovariance μ u z := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro w
  rw [posteriorCovariance, InnerProductSpace.continuousLinearMapOfBilin_apply]
  change covarianceBilin ((posterior μ u z).map (Real.exp u • ContinuousLinearMap.id ℝ E)) v w = _
  rw [covarianceBilin_map (memLp_posterior_nat μ u z 2)]
  simp [dataPosteriorCovariance, ContinuousLinearMap.adjoint_id, InnerProductSpace.continuousLinearMapOfBilin_apply,
    pow_two, smul_apply, inner_smul_left, mul_assoc]
lemma trace_posteriorCovariance_eq_scaled_dataCovariance (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) : operatorTrace (posteriorCovariance μ u z) =
      (Real.exp u)^2 * operatorTrace (dataPosteriorCovariance μ u z) := by
  rw [posteriorCovariance_eq_scaled_dataCovariance, map_smul]
  rfl
lemma covarianceEnergy_eq_scaled_dataCovariance (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) : covarianceEnergy μ u z =
      (Real.exp u)^4 * operatorTrace ((dataPosteriorCovariance μ u z).comp (dataPosteriorCovariance μ u z)) := by
  unfold covarianceEnergy
  rw [posteriorCovariance_eq_scaled_dataCovariance]
  have he (a : ℝ) (C : E →L[ℝ] E) : (a • C).comp (a • C) = a^2 • C.comp C := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul, smul_smul, pow_two]
  rw [he, map_smul]
  simp only [smul_eq_mul, ← pow_mul]
lemma trace_dataPosteriorCovariance_eq_centered_error (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) : operatorTrace (dataPosteriorCovariance μ u z) =
      ∫ x, ‖x-∫ y, y ∂posterior μ u z‖^2 ∂posterior μ u z :=
  (integral_centered_norm_sq (posterior μ u z) (memLp_posterior_nat μ u z 2)).symm
lemma dataPosteriorCovariance_eq_rescaled (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) : dataPosteriorCovariance μ u z = (Real.exp (-u))^2 • posteriorCovariance μ u z := by
  rw [posteriorCovariance_eq_scaled_dataCovariance, smul_smul, ← mul_pow, ← Real.exp_add]
  simp
lemma trace_dataPosteriorCovariance_eq_rescaled (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) : operatorTrace (dataPosteriorCovariance μ u z) =
      (Real.exp (-u))^2 * operatorTrace (posteriorCovariance μ u z) := by
  rw [dataPosteriorCovariance_eq_rescaled, map_smul]
  rfl
end SqrtDiffusion.Channel
