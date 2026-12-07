import SqrtDiffusion.Channel.Differentiation
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma posterior_integral_eq_normalized {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) (z : E) (f : E → F) :
    ∫ x, f x ∂posterior μ u z =
      (normalizer μ u z)⁻¹ • ∫ x, quadraticWeight (Real.exp u) z x • f x ∂μ := by
  change ∫ x, f x ∂μ.tilted (fun x => -‖z - Real.exp u • x‖ ^ 2 / 2) = _
  rw [integral_tilted]
  simp_rw [div_eq_inv_mul, mul_smul]
  rw [integral_smul]
  simp only [normalizer, quadraticNormalizer, quadraticWeight, div_eq_inv_mul]

lemma weighted_integral_eq_normalizer_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) (z : E) (f : E → F) :
    ∫ x, quadraticWeight (Real.exp u) z x • f x ∂μ =
      normalizer μ u z • ∫ x, f x ∂posterior μ u z := by
  rw [posterior_integral_eq_normalized, smul_smul,
    mul_inv_cancel₀ (normalizer_pos μ u z).ne', one_smul]

lemma posterior_integral_innerSL (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) (z : E)
    (hμ : MemLp id 2 μ) :
    ∫ x, innerSL ℝ (Real.exp u • x - z) ∂posterior μ u z =
      innerSL ℝ (posteriorMean μ u z - z) := by
  have hi : Integrable (fun x : E => Real.exp u • x) (posterior μ u z) :=
    ((memLp_posterior μ u z hμ).integrable (by norm_num)).smul (Real.exp u)
  have hd : Integrable (fun x : E => Real.exp u • x - z) (posterior μ u z) := hi.sub (integrable_const z)
  rw [(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).integral_comp_comm hd,
    integral_sub hi (integrable_const z)]
  simp [← posteriorMean_eq_integral]

lemma hasFDerivAt_normalizer (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) :
    HasFDerivAt (normalizer μ u)
      (normalizer μ u z • innerSL ℝ (posteriorMean μ u z - z)) z := by
  have hi : Integrable (fun x : E => ‖x‖) μ := (hμ.integrable (by norm_num)).norm
  have h := hasFDerivAt_quadraticNormalizer μ hi (Real.exp u) z
  convert h using 1
  · rfl
  rw [← posterior_integral_innerSL μ u z hμ, ← weighted_integral_eq_normalizer_smul]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [← neg_sub (Real.exp u • x) z, map_neg, smul_neg, neg_smul, neg_neg]

lemma hasFDerivAt_log_normalizer (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) :
    HasFDerivAt (fun w => Real.log (normalizer μ u w))
      (innerSL ℝ (posteriorMean μ u z - z)) z := by
  have h := (hasFDerivAt_normalizer μ hμ u z).log (normalizer_pos μ u z).ne'
  simpa only [smul_smul, inv_mul_cancel₀ (normalizer_pos μ u z).ne', one_smul] using h

lemma hasFDerivAt_log_outputDensity (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) :
    HasFDerivAt (fun w => Real.log (outputDensity μ u w))
      (innerSL ℝ (posteriorMean μ u z - z)) z := by
  have h := ((hasFDerivAt_normalizer μ hμ u z).const_mul (gaussianConstant ι)).log
    (outputDensity_pos μ u z).ne'
  convert h using 1
  · rfl
  simp only [smul_smul]
  rw [inv_mul_cancel₀ (show gaussianConstant ι * normalizer μ u z ≠ 0 from (outputDensity_pos μ u z).ne'), one_smul]

lemma fderiv_log_outputDensity (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) :
    fderiv ℝ (fun w => Real.log (outputDensity μ u w)) z =
      innerSL ℝ (posteriorMean μ u z - z) :=
  (hasFDerivAt_log_outputDensity μ hμ u z).fderiv

end SqrtDiffusion.Channel
