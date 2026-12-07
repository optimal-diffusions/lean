import SqrtDiffusion.Channel.PolynomialDifferentiation

/-! Derivatives of posterior polynomial expectations. Finite prior second
moments suffice; higher observable moments are supplied by Gaussian damping.
The final derivative is the posterior covariance with the scaled signal. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

lemma hasFDerivAt_posteriorPolynomialIntegral_raw {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (u : ℝ) (z : E)
    {f : E → F} (hf : Continuous f) (K : ℝ) (hK : 0 ≤ K) (n : ℕ)
    (hbound : ∀ x, ‖f x‖ ≤ K * ‖x‖^n) :
    HasFDerivAt (fun w => ∫ x, f x ∂posterior μ u w)
      ((normalizer μ u z)⁻¹ •
        (∫ x, ((-quadraticWeight (Real.exp u) z x) • innerSL ℝ (z - Real.exp u • x)).smulRight (f x) ∂μ) +
        (-(normalizer μ u z ^ 2)⁻¹ •
          (normalizer μ u z • innerSL ℝ (posteriorMean μ u z - z))).smulRight
          (∫ x, quadraticWeight (Real.exp u) z x • f x ∂μ)) z := by
  have hi := (hasDerivAt_inv (normalizer_pos μ u z).ne').comp_hasFDerivAt z
    (hasFDerivAt_normalizer μ hμ u z)
  have h := hi.smul (hasFDerivAt_integral_weighted_polynomial μ (Real.exp u) (Real.exp_pos _) z hf K hK n hbound)
  convert h using 1
  · funext w
    exact posterior_integral_eq_normalized μ u w f
  · rfl

lemma hasFDerivAt_posteriorPolynomialIntegral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (u : ℝ) (z : E)
    {f : E → F} (hf : Continuous f) (K : ℝ) (hK : 0 ≤ K) (n : ℕ)
    (hbound : ∀ x, ‖f x‖ ≤ K * ‖x‖^n) :
    HasFDerivAt (fun w => ∫ x, f x ∂posterior μ u w)
      ((∫ x, (innerSL ℝ (Real.exp u • x - z)).smulRight (f x) ∂posterior μ u z) -
        (innerSL ℝ (posteriorMean μ u z - z)).smulRight (∫ x, f x ∂posterior μ u z)) z := by
  convert hasFDerivAt_posteriorPolynomialIntegral_raw μ hμ u z hf K hK n hbound using 1
  rw [posterior_integral_eq_normalized]
  have heq : (fun x : E => quadraticWeight (Real.exp u) z x •
      (innerSL ℝ (Real.exp u • x - z)).smulRight (f x)) =
      (fun x => ((-quadraticWeight (Real.exp u) z x) • innerSL ℝ (z - Real.exp u • x)).smulRight (f x)) := by
    funext x
    apply ContinuousLinearMap.ext
    intro v
    rw [← neg_sub (Real.exp u • x) z, map_neg, smul_neg, neg_smul, neg_neg]
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply, smul_smul, smul_eq_mul]
  rw [heq, weighted_integral_eq_normalizer_smul μ u z f, sub_eq_add_neg]
  congr 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [neg_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_smul, smul_eq_mul, mul_assoc]
  field_simp [(normalizer_pos μ u z).ne']
  simp only [neg_smul]

lemma integrable_posterior_polynomial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) (z : E)
    {f : E → F} (hf : Continuous f) (K : ℝ) (n : ℕ)
    (hbound : ∀ x, ‖f x‖ ≤ K * ‖x‖^n) : Integrable f (posterior μ u z) := by
  apply ((integrable_norm_pow_posterior μ u z n).const_mul K).mono' hf.aestronglyMeasurable
  exact Filter.Eventually.of_forall hbound

lemma integrable_posterior_polynomial_rank {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) (z c : E)
    {f : E → F} (hf : Continuous f) (K : ℝ) (n : ℕ)
    (hbound : ∀ x, ‖f x‖ ≤ K * ‖x‖^n) :
    Integrable (fun x => (innerSL ℝ (Real.exp u • x - c)).smulRight (f x)) (posterior μ u z) := by
  have hi : Integrable (fun x : E => K * (Real.exp u * ‖x‖^(n+1) + ‖c‖ * ‖x‖^n)) (posterior μ u z) :=
    (((integrable_norm_pow_posterior μ u z (n+1)).const_mul _).add
      ((integrable_norm_pow_posterior μ u z n).const_mul _)).const_mul _
  apply hi.mono' (by fun_prop)
  filter_upwards [] with x
  rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
  have hn : ‖Real.exp u • x - c‖ ≤ Real.exp u * ‖x‖ + ‖c‖ := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using norm_sub_le (Real.exp u • x) c
  calc
    _ ≤ (Real.exp u * ‖x‖ + ‖c‖) * (K * ‖x‖^n) :=
      mul_le_mul hn (hbound x) (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_succ]; ring

lemma hasFDerivAt_posteriorPolynomialIntegral_centered {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (u : ℝ) (z : E)
    {f : E → F} (hf : Continuous f) (K : ℝ) (hK : 0 ≤ K) (n : ℕ)
    (hbound : ∀ x, ‖f x‖ ≤ K * ‖x‖^n) :
    HasFDerivAt (fun w => ∫ x, f x ∂posterior μ u w)
      (∫ x, (innerSL ℝ (Real.exp u • x - posteriorMean μ u z)).smulRight (f x) ∂posterior μ u z) z := by
  convert hasFDerivAt_posteriorPolynomialIntegral μ hμ u z hf K hK n hbound using 1
  have hi := integrable_posterior_polynomial μ u z hf K n hbound
  let L := ContinuousLinearMap.smulRightL ℝ E F (innerSL ℝ (posteriorMean μ u z - z))
  have hL := L.integral_comp_comm hi
  change (∫ x, (innerSL ℝ (posteriorMean μ u z - z)).smulRight (f x) ∂posterior μ u z) =
    (innerSL ℝ (posteriorMean μ u z - z)).smulRight (∫ x, f x ∂posterior μ u z) at hL
  have hLi := L.integrable_comp hi
  change Integrable (fun x => (innerSL ℝ (posteriorMean μ u z - z)).smulRight (f x)) (posterior μ u z) at hLi
  rw [← hL, ← integral_sub (integrable_posterior_polynomial_rank μ u z z hf K n hbound) hLi]
  apply integral_congr_ae
  filter_upwards [] with x
  apply ContinuousLinearMap.ext
  intro v
  simp only [sub_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_sub_left, sub_smul]
  abel

end SqrtDiffusion.Channel
