import SqrtDiffusion.Channel.JointDifferentiation
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma trace_centered_covariance (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) :
    operatorTrace (InnerProductSpace.continuousLinearMapOfBilin (covarianceBilin μ)) =
      (∫ y, ‖y‖ ^ 2 ∂μ) - ‖∫ y, y ∂μ‖ ^ 2 := by
  rw [centered_operator_eq_rank_integral μ hμ 0, map_sub,
    ← operatorTrace.integral_comp_comm (integrable_rank_residual μ hμ 0)]
  simp only [sub_zero, operatorTrace_smulRight, innerSL_apply_apply, real_inner_self_eq_norm_sq]

lemma trace_posteriorCovariance (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) :
    operatorTrace (posteriorCovariance μ u z) =
      (∫ x, ‖Real.exp u • x‖ ^ 2 ∂posterior μ u z) - ‖posteriorMean μ u z‖ ^ 2 := by
  rw [posteriorCovariance, trace_centered_covariance _ (memLp_signalPosterior μ u z hμ)]
  change (∫ y, ‖y‖ ^ 2 ∂(posterior μ u z).map (fun x => Real.exp u • x)) - _ = _
  rw [integral_map (by fun_prop) (by fun_prop)]
  rfl

lemma posterior_integral_residual_signal (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) :
    (∫ x, inner ℝ (z - Real.exp u • x) (Real.exp u • x) ∂posterior μ u z) =
      inner ℝ (z - posteriorMean μ u z) (posteriorMean μ u z) -
        operatorTrace (posteriorCovariance μ u z) := by
  have hY := (memLp_posterior μ u z hμ).const_smul (Real.exp u)
  change MemLp (fun x : E => Real.exp u • x) 2 (posterior μ u z) at hY
  have hi := hY.integrable (by norm_num)
  simp_rw [inner_sub_left, real_inner_self_eq_norm_sq]
  rw [integral_sub (hi.const_inner z) hY.integrable_norm_pow',
    integral_inner hi, ← posteriorMean_eq_integral, trace_posteriorCovariance μ hμ u z]
  ring

lemma hasDerivAt_log_normalizer_time (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) :
    HasDerivAt (fun v => Real.log (normalizer μ v z))
      (inner ℝ (z - posteriorMean μ u z) (posteriorMean μ u z) -
        operatorTrace (posteriorCovariance μ u z)) u := by
  have h := (hasDerivAt_normalizer_time μ hμ u z).log (normalizer_pos μ u z).ne'
  convert h using 1
  rw [← posterior_integral_residual_signal μ hμ u z, posterior_integral_eq_normalized]
  simp only [smul_eq_mul, div_eq_inv_mul]

lemma hasDerivAt_log_normalizer_along_mean (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {Z : ℝ → E} {u : ℝ}
    (hZ : HasDerivAt Z (posteriorMean μ u (Z u)) u) :
    HasDerivAt (fun v => Real.log (normalizer μ v (Z v)))
      (-operatorTrace (posteriorCovariance μ u (Z u))) u := by
  have h := hasDerivAt_along_curve_of_partials
    (differentiableAt_log_normalizer_joint μ hμ u (Z u))
    (hasDerivAt_log_normalizer_time μ hμ u (Z u))
    (hasFDerivAt_log_normalizer μ hμ u (Z u)) hZ
  convert h using 1
  simp only [innerSL_apply_apply, inner_sub_left]
  ring

/-- Log of the posterior density with respect to the original-data prior. -/
noncomputable def posteriorLogDensity (μ : Measure E) (u : ℝ) (z x : E) : ℝ :=
  -‖z - Real.exp u • x‖ ^ 2 / 2 - Real.log (normalizer μ u z)

lemma exp_posteriorLogDensity (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z x : E) :
    Real.exp (posteriorLogDensity μ u z x) =
      quadraticWeight (Real.exp u) z x / normalizer μ u z := by
  rw [posteriorLogDensity, Real.exp_sub, Real.exp_log (normalizer_pos μ u z)]
  rfl

lemma posterior_eq_withDensity_exp_log (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) :
    posterior μ u z = μ.withDensity (fun x => ENNReal.ofReal
      (Real.exp (posteriorLogDensity μ u z x))) := by
  simp only [exp_posteriorLogDensity]
  exact posterior_eq_withDensity μ u z

lemma hasDerivAt_posteriorLogDensity_along_mean (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {Z : ℝ → E} {u : ℝ}
    (hZ : HasDerivAt Z (posteriorMean μ u (Z u)) u) (x : E) :
    HasDerivAt (fun v => posteriorLogDensity μ v (Z v) x)
      (inner ℝ (Z u - posteriorMean μ u (Z u))
        (Real.exp u • x - posteriorMean μ u (Z u)) -
        (‖Real.exp u • x - posteriorMean μ u (Z u)‖ ^ 2 -
          operatorTrace (posteriorCovariance μ u (Z u)))) u := by
  have hw := (((hZ.sub ((Real.hasDerivAt_exp u).smul_const x)).norm_sq.neg).mul_const (1/2))
  have h := hw.sub (hasDerivAt_log_normalizer_along_mean μ hμ hZ)
  convert h using 1
  · ext v
    simp [posteriorLogDensity, div_eq_mul_inv]
  · simp only [Pi.sub_apply, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right]
    rw [real_inner_comm (posteriorMean μ u (Z u)) (Real.exp u • x)]
    ring

end SqrtDiffusion.Channel
