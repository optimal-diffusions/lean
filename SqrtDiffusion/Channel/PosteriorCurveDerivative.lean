import SqrtDiffusion.Channel.JointPolynomialDifferentiation
/-! Differentiation of fixed-original-data posterior polynomial expectations
along any differentiable observation curve, including the raw normalized-mean
time derivative. Gaussian damping handles all conditional polynomial moments. -/

open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma integrable_weighted_polynomial_joint_derivative {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (μ : Measure E) [IsFiniteMeasure μ]
    (p : ℝ × E) (hp : 0 < p.1) {f : E → F} (hf : Continuous f)
    (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (hbound : ∀ x, ‖f x‖ ≤ K*‖x‖^n) :
    Integrable (fun x => (((-quadraticWeight p.1 p.2 x) • innerSL ℝ (p.2-p.1•x)).comp
      (channelResidualDerivative x)).smulRight (f x)) μ := by
  obtain ⟨B,hB,hb⟩ := exists_bound_polynomial_joint_weight_derivative (ι := ι)
    p.1 p.1 hp ‖p.2‖ (norm_nonneg _) n
  apply (integrable_const (K*B)).mono'
  · apply Continuous.aestronglyMeasurable
    apply (ContinuousLinearMap.smulRightL ℝ (ℝ × E) F).continuous₂.comp₂ _ hf
    apply Continuous.clm_comp
    · unfold quadraticWeight
      fun_prop
    · unfold channelResidualDerivative
      exact continuous_const.sub
        (ContinuousLinearMap.smulRightL ℝ (ℝ × E) E (ContinuousLinearMap.fst ℝ ℝ E)).continuous
  filter_upwards [] with x
  rw [ContinuousLinearMap.norm_smulRight_apply]
  have hw : 0 ≤ quadraticWeight p.1 p.2 x := (quadraticWeight_pos _ _ _).le
  have hc : ‖((-quadraticWeight p.1 p.2 x) • innerSL ℝ (p.2-p.1•x)).comp
      (channelResidualDerivative x)‖ ≤ quadraticWeight p.1 p.2 x * ‖p.2-p.1•x‖ * (1+‖x‖) := by
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (quadraticWeight_pos _ _ _), innerSL_apply_norm]
    exact mul_le_mul_of_nonneg_left (norm_channelResidualDerivative_le x) (by positivity)
  calc
    _ ≤ (quadraticWeight p.1 p.2 x * ‖p.2-p.1•x‖ * (1+‖x‖)) * (K*‖x‖^n) :=
      mul_le_mul hc (hbound x) (norm_nonneg _) (by positivity)
    _ = K * (quadraticWeight p.1 p.2 x * ‖p.2-p.1•x‖ * (1+‖x‖) * ‖x‖^n) := by ring
    _ ≤ K*B := mul_le_mul_of_nonneg_left (hb p.1 p.2 x le_rfl le_rfl le_rfl) hK

lemma hasDerivAt_integral_weighted_polynomial_along_curve {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (μ : Measure E) [IsFiniteMeasure μ]
    {Z : ℝ → E} {u : ℝ} {v : E} (hZ : HasDerivAt Z v u)
    {f : E → F} (hf : Continuous f) (K : ℝ) (hK : 0 ≤ K) (n : ℕ)
    (hbound : ∀ x, ‖f x‖ ≤ K*‖x‖^n) :
    HasDerivAt (fun t => ∫ x, quadraticWeight (Real.exp t) (Z t) x • f x ∂μ)
      (∫ x, (quadraticWeight (Real.exp u) (Z u) x * inner ℝ (Z u-Real.exp u•x) (Real.exp u•x-v)) • f x ∂μ) u := by
  have h := (hasFDerivAt_integral_weighted_polynomial_joint μ (Real.exp u,Z u) (Real.exp_pos u)
    hf K hK n hbound).comp_hasDerivAt u ((Real.hasDerivAt_exp u).prodMk hZ)
  convert h using 1
  · rfl
  rw [ContinuousLinearMap.integral_apply (integrable_weighted_polynomial_joint_derivative μ
    (Real.exp u,Z u) (Real.exp_pos u) hf K hK n hbound)]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, smul_apply,
    innerSL_apply_apply, channelResidualDerivative_apply, smul_eq_mul]
  congr 1
  rw [inner_sub_right, inner_sub_right]
  ring
lemma hasDerivAt_posteriorPolynomialIntegral_along_curve {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (μ : Measure E) [IsProbabilityMeasure μ]
    {Z : ℝ → E} {u : ℝ} {v : E} (hZ : HasDerivAt Z v u)
    {f : E → F} (hf : Continuous f) (K : ℝ) (hK : 0 ≤ K) (n : ℕ)
    (hbound : ∀ x, ‖f x‖ ≤ K*‖x‖^n) :
    HasDerivAt (fun t => ∫ x, f x ∂posterior μ t (Z t))
      ((∫ x, (inner ℝ (Z u-Real.exp u•x) (Real.exp u•x-v)) • f x ∂posterior μ u (Z u)) -
       (∫ x, inner ℝ (Z u-Real.exp u•x) (Real.exp u•x-v) ∂posterior μ u (Z u)) •
         (∫ x, f x ∂posterior μ u (Z u))) u := by
  have hI := hasDerivAt_integral_weighted_polynomial_along_curve μ hZ hf K hK n hbound
  have hN := hasDerivAt_integral_weighted_polynomial_along_curve μ hZ
    (f := fun _ => (1:ℝ)) continuous_const 1 (by norm_num) 0 (by intro x; simp)
  simp only [smul_eq_mul, mul_one] at hN
  have h := (hN.inv (normalizer_pos μ u (Z u)).ne').smul hI
  convert h using 1
  · funext t
    exact posterior_integral_eq_normalized μ t (Z t) f
  simp only [posterior_integral_eq_normalized, smul_smul, smul_eq_mul]
  simp only [div_eq_mul_inv, pow_two, normalizer, quadraticNormalizer, Pi.inv_apply]
  module
lemma hasDerivAt_posteriorMean_along_curve_raw (μ : Measure E) [IsProbabilityMeasure μ]
    {Z : ℝ → E} {u : ℝ} {v : E} (hZ : HasDerivAt Z v u) :
    HasDerivAt (fun t => posteriorMean μ t (Z t))
      (posteriorMean μ u (Z u) +
        (∫ x, (inner ℝ (Z u-Real.exp u•x) (Real.exp u•x-v)) • (Real.exp u•x) ∂posterior μ u (Z u)) -
        (∫ x, inner ℝ (Z u-Real.exp u•x) (Real.exp u•x-v) ∂posterior μ u (Z u)) • posteriorMean μ u (Z u)) u := by
  have hI := hasDerivAt_posteriorPolynomialIntegral_along_curve μ hZ
    (f := id) continuous_id 1 (by norm_num) 1 (by intro x; simp)
  have h := (Real.hasDerivAt_exp u).smul hI
  convert h using 1
  · funext t
    rw [posteriorMean_eq_integral, integral_smul]
    rfl
  simp only [posteriorMean_eq_smul_integral, id_eq]
  have he : (∫ x, (inner ℝ (Z u-Real.exp u•x) (Real.exp u•x-v)) • (Real.exp u•x) ∂posterior μ u (Z u)) =
      Real.exp u • ∫ x, (inner ℝ (Z u-Real.exp u•x) (Real.exp u•x-v)) • x ∂posterior μ u (Z u) := by
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [] with x
    exact smul_comm _ _ _
  rw [he]
  simp only [smul_sub, smul_smul]
  module
end SqrtDiffusion.Channel
