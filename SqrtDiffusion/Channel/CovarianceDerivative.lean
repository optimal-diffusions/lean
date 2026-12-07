import SqrtDiffusion.Channel.Score
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma integrable_rank_residual (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (z : E) :
    Integrable (fun y => (innerSL ℝ (y - z)).smulRight y) μ := by
  have hi : Integrable (fun y : E => ‖y‖ ^ 2 + ‖z‖ * ‖y‖) μ :=
    hμ.norm.integrable_sq.add ((hμ.integrable (by norm_num)).norm.const_mul ‖z‖)
  apply hi.mono' (by fun_prop)
  filter_upwards [] with y
  rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
  calc
    ‖y - z‖ * ‖y‖ ≤ (‖y‖ + ‖z‖) * ‖y‖ := mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
    _ = _ := by ring

lemma centered_operator_eq_rank_integral (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (z : E) :
    InnerProductSpace.continuousLinearMapOfBilin (covarianceBilin μ) =
      (∫ y, (innerSL ℝ (y - z)).smulRight y ∂μ) -
        (innerSL ℝ ((∫ y, y ∂μ) - z)).smulRight (∫ y, y ∂μ) := by
  ext v : 1
  apply ext_inner_right ℝ
  intro w
  rw [InnerProductSpace.continuousLinearMapOfBilin_apply, covarianceBilin_apply_eq_cov hμ]
  have hv : MemLp (fun y : E => inner ℝ v y) 2 μ := hμ.const_inner (𝕜 := ℝ) v
  have hw : MemLp (fun y : E => inner ℝ w y) 2 μ := hμ.const_inner (𝕜 := ℝ) w
  have hvz : MemLp (fun y : E => inner ℝ v y - inner ℝ v z) 2 μ := hv.sub (memLp_const _)
  rw [← covariance_sub_const_left (hv.integrable (by norm_num)) (inner ℝ v z),
    covariance_eq_sub hvz hw]
  rw [sub_apply, ContinuousLinearMap.integral_apply (integrable_rank_residual μ hμ z)]
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_sub_left, inner_smul_left,
    conj_trivial]
  have hvzr : MemLp (fun y : E => inner ℝ y v - inner ℝ z v) 2 μ := by
    simpa only [real_inner_comm] using hvz
  have hp : MemLp (fun y : E => (inner ℝ y v - inner ℝ z v) • y) 1 μ := hvzr.smul hμ
  rw [← real_inner_comm (∫ x, (inner ℝ x v - inner ℝ z v) • x ∂μ) w,
    ← integral_inner (hp.integrable le_rfl)]
  simp only [inner_smul_right, Pi.mul_apply]
  have hi : Integrable (fun y : E => y) μ := hμ.integrable (by norm_num)
  rw [integral_sub (hv.integrable (by norm_num)) (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]
  simp_rw [real_inner_comm v, real_inner_comm w]
  rw [integral_inner hi, integral_inner hi]

lemma integrable_weighted_signal (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (a : ℝ) (z : E) :
    Integrable (fun x => quadraticWeight a z x • (a • x)) μ := by
  have hi : Integrable (fun x : E => |a| * ‖x‖) μ :=
    (hμ.integrable (by norm_num)).norm.const_mul |a|
  apply hi.mono' (by unfold quadraticWeight; fun_prop)
  filter_upwards [] with x
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (quadraticWeight_pos a z x)]
  calc
    quadraticWeight a z x * ‖a • x‖ ≤ 1 * ‖a • x‖ :=
      mul_le_mul_of_nonneg_right (quadraticWeight_le_one a z x) (norm_nonneg _)
    _ = |a| * ‖x‖ := by simp [norm_smul, Real.norm_eq_abs]

lemma hasFDerivAt_weighted_signal_integral (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (a : ℝ) (z : E) :
    HasFDerivAt (fun w => ∫ x, quadraticWeight a w x • (a • x) ∂μ)
      (∫ x, ((-quadraticWeight a z x) • innerSL ℝ (z - a • x)).smulRight (a • x) ∂μ) z := by
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Metric.ball z 1)
    (bound := fun x => (‖z‖ + 1) * |a| * ‖x‖ + |a| ^ 2 * ‖x‖ ^ 2)
    (Metric.ball_mem_nhds z (by norm_num))
  · exact Filter.Eventually.of_forall fun w => by unfold quadraticWeight; fun_prop
  · exact integrable_weighted_signal μ hμ a z
  · unfold quadraticWeight
    fun_prop
  · filter_upwards [] with x w hw
    rw [ContinuousLinearMap.norm_smulRight_apply]
    apply (mul_le_mul_of_nonneg_right (norm_quadraticWeight_deriv_le a w x) (norm_nonneg _)).trans
    have hw' : ‖w - z‖ < 1 := by simpa [dist_eq_norm] using hw
    have hh := norm_add_le (w-z) z
    simp only [sub_add_cancel] at hh
    have hn : ‖w‖ ≤ ‖z‖ + 1 := by linarith
    rw [norm_smul, Real.norm_eq_abs]
    calc
      (‖w‖ + |a| * ‖x‖) * (|a| * ‖x‖) ≤
        (‖z‖ + 1 + |a| * ‖x‖) * (|a| * ‖x‖) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (abs_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  · exact ((hμ.integrable (by norm_num)).norm.const_mul ((‖z‖ + 1) * |a|)).add
      (hμ.norm.integrable_sq.const_mul (|a| ^ 2))
  · filter_upwards [] with x w _
    exact (hasFDerivAt_quadraticWeight a w x).smul_const _

lemma posteriorMean_eq_normalized_integral (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) :
    posteriorMean μ u z = (normalizer μ u z)⁻¹ •
      ∫ x, quadraticWeight (Real.exp u) z x • (Real.exp u • x) ∂μ := by
  rw [posteriorMean_eq_integral, posterior_integral_eq_normalized]

lemma hasFDerivAt_posteriorMean_raw (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) :
    HasFDerivAt (posteriorMean μ u)
      ((normalizer μ u z)⁻¹ •
        (∫ x, ((-quadraticWeight (Real.exp u) z x) • innerSL ℝ (z - Real.exp u • x)).smulRight
          (Real.exp u • x) ∂μ) +
        (-(normalizer μ u z ^ 2)⁻¹ •
          (normalizer μ u z • innerSL ℝ (posteriorMean μ u z - z))).smulRight
          (∫ x, quadraticWeight (Real.exp u) z x • (Real.exp u • x) ∂μ)) z := by
  have hi := (hasDerivAt_inv (normalizer_pos μ u z).ne').comp_hasFDerivAt z
    (hasFDerivAt_normalizer μ hμ u z)
  have h := hi.smul (hasFDerivAt_weighted_signal_integral μ hμ (Real.exp u) z)
  convert h using 1
  · funext w
    exact posteriorMean_eq_normalized_integral μ u w
  · rfl

lemma hasFDerivAt_posteriorMean_integral (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) :
    HasFDerivAt (posteriorMean μ u)
      ((∫ x, (innerSL ℝ (Real.exp u • x - z)).smulRight (Real.exp u • x) ∂posterior μ u z) -
        (innerSL ℝ (posteriorMean μ u z - z)).smulRight (posteriorMean μ u z)) z := by
  convert hasFDerivAt_posteriorMean_raw μ hμ u z using 1
  rw [posterior_integral_eq_normalized]
  have heq : (fun x : E => quadraticWeight (Real.exp u) z x •
      (innerSL ℝ (Real.exp u • x - z)).smulRight (Real.exp u • x)) =
      (fun x => ((-quadraticWeight (Real.exp u) z x) • innerSL ℝ (z - Real.exp u • x)).smulRight
        (Real.exp u • x)) := by
    funext x
    ext v : 1
    rw [← neg_sub (Real.exp u • x) z, map_neg, smul_neg, neg_smul, neg_neg]
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply, smul_smul, smul_eq_mul, mul_assoc]
  rw [heq]
  have hn := weighted_integral_eq_normalizer_smul μ u z (fun x => Real.exp u • x)
  rw [← posteriorMean_eq_integral] at hn
  rw [hn, sub_eq_add_neg]
  congr 1
  ext v : 1
  simp only [neg_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_smul, smul_eq_mul, mul_assoc]
  field_simp [(normalizer_pos μ u z).ne']
  simp only [neg_smul]

lemma posteriorCovariance_eq_rank_integral (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) :
    posteriorCovariance μ u z =
      (∫ x, (innerSL ℝ (Real.exp u • x - z)).smulRight (Real.exp u • x) ∂posterior μ u z) -
        (innerSL ℝ (posteriorMean μ u z - z)).smulRight (posteriorMean μ u z) := by
  rw [posteriorCovariance, centered_operator_eq_rank_integral _ (memLp_signalPosterior μ u z hμ) z]
  change (∫ y, (innerSL ℝ (y-z)).smulRight y ∂(posterior μ u z).map (fun x => Real.exp u • x)) - _ = _
  rw [integral_map (by fun_prop) (by fun_prop)]
  rfl

lemma hasFDerivAt_posteriorMean (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) :
    HasFDerivAt (posteriorMean μ u) (posteriorCovariance μ u z) z := by
  rw [posteriorCovariance_eq_rank_integral μ hμ u z]
  exact hasFDerivAt_posteriorMean_integral μ hμ u z

lemma fderiv_posteriorMean (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) :
    fderiv ℝ (posteriorMean μ u) z = posteriorCovariance μ u z :=
  (hasFDerivAt_posteriorMean μ hμ u z).fderiv

end SqrtDiffusion.Channel
