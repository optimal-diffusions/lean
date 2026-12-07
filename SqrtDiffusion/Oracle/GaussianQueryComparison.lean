import SqrtDiffusion.Oracle.LocalizationDensity
import SqrtDiffusion.Oracle.GaussianMixtureLower
import SqrtDiffusion.Posterior.ChannelEulerCovariance

/-! # Actual fixed-data Gaussian query versus localization mixture

The reference density is the actual conditional posterior-mixture kernel.
Its lower bound is proved by finite-integral exponential Jensen.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Oracle

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem queryGaussianDensity_at_own_query (a : ℝ) (ha : 0 < a) (x y g : E) :
    queryGaussianDensity a x y (estimateQuery a x y g) =
      queryDensityNormalizer (ι := ι) a * Real.exp (-‖g‖ ^ 2 / 2) := by
  rw [queryGaussianDensity_eq_scaled a ha]
  have he : queryScale a • estimateQuery a x y g - x - a • y = Real.sqrt a • g := by
    unfold estimateQuery
    rw [smul_smul, mul_inv_cancel₀ (queryScale_pos ha).ne', one_smul]
    abel
  rw [he, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt ha.le]
  congr 2
  field_simp

/-- Pointwise fixed-Gaussian density ratio with the exact Gaussian likelihood exponent. -/
theorem queryGaussianDensity_ratio (a : ℝ) (ha : 0 < a) (x yStar y g : E) :
    queryGaussianDensity a x y (estimateQuery a x yStar g) =
      queryGaussianDensity a x yStar (estimateQuery a x yStar g) *
        Real.exp (Real.sqrt a * ⟪g, y - yStar⟫ - a * ‖y - yStar‖ ^ 2 / 2) := by
  rw [queryGaussianDensity_eq_scaled a ha, queryGaussianDensity_at_own_query a ha]
  have he : queryScale a • estimateQuery a x yStar g - x - a • y =
      Real.sqrt a • (g - Real.sqrt a • (y - yStar)) := by
    unfold estimateQuery
    rw [smul_smul, mul_inv_cancel₀ (queryScale_pos ha).ne', one_smul]
    module_nf
    rw [Real.sq_sqrt ha.le]
  rw [he, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt ha.le]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, Real.sq_sqrt ha.le]
  field_simp
  ring

theorem localizationDensity_at_query_eq_likelihood (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (ha : 0 < a) (x yStar g : E) :
    localizationDensity prior u a x (estimateQuery a x yStar g) =
      queryGaussianDensity a x yStar (estimateQuery a x yStar g) *
        ∫ y, Real.exp (mixtureComparisonExponent a g (yStar - Channel.posteriorMean prior u x)
          (Channel.posteriorFluctuation prior u x) y) ∂Channel.posterior prior u x := by
  unfold localizationDensity
  have he (y : E) : Channel.posteriorFluctuation prior u x y -
      (yStar - Channel.posteriorMean prior u x) = Real.exp u • y - yStar := by
    unfold Channel.posteriorFluctuation
    abel
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [queryGaussianDensity_ratio a ha]
  unfold mixtureComparisonExponent
  rw [he]

/-- The actual fixed Gaussian density is bounded by the actual localization mixture. -/
theorem queryGaussianDensity_le_localizationDensity (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (ha : 0 < a) (x yStar g : E) :
    queryGaussianDensity a x yStar (estimateQuery a x yStar g) ≤
      Real.exp (Real.sqrt a * ⟪g, yStar - Channel.posteriorMean prior u x⟫ +
        a / 2 * (‖yStar - Channel.posteriorMean prior u x‖ ^ 2 +
          Matrix.trace (Posterior.channelCovarianceMatrix prior u x))) *
        localizationDensity prior u a x (estimateQuery a x yStar g) := by
  have hUmeas : Measurable (Channel.posteriorFluctuation prior u x) := by
    unfold Channel.posteriorFluctuation
    fun_prop
  have hU : MemLp (Channel.posteriorFluctuation prior u x) 2 (Channel.posterior prior u x) :=
    Channel.memLp_posteriorFluctuation prior u x 2
  have h := gaussian_mixture_jensen_lower (Channel.posterior prior u x) a ha g
    (yStar - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x)
    hUmeas hU (Channel.integral_posteriorFluctuation prior u x)
  have htrace : (∫ y, ‖Channel.posteriorFluctuation prior u x y‖ ^ 2
      ∂Channel.posterior prior u x) = Matrix.trace (Posterior.channelCovarianceMatrix prior u x) := by
    rw [Channel.integral_posteriorFluctuation_norm_sq]
    change LinearMap.trace ℝ E (Channel.posteriorCovariance prior u x).toLinearMap = _
    rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun ι ℝ)]
    change (∑ i, ⟪EuclideanSpace.basisFun ι ℝ i, Channel.posteriorCovariance prior u x
      (EuclideanSpace.basisFun ι ℝ i)⟫) =
      ∑ i, ⟪Channel.posteriorCovariance prior u x (EuclideanSpace.basisFun ι ℝ i), EuclideanSpace.basisFun ι ℝ i⟫
    exact Finset.sum_congr rfl (fun i _ => real_inner_comm _ _)
  rw [htrace] at h
  rw [localizationDensity_at_query_eq_likelihood prior u a ha]
  have hprod := mul_le_mul_of_nonneg_left h
    (queryGaussianDensity_pos a ha x yStar (estimateQuery a x yStar g)).le
  have hscale := mul_le_mul_of_nonneg_left hprod (Real.exp_pos
    (Real.sqrt a * ⟪g, yStar - Channel.posteriorMean prior u x⟫ +
      a / 2 * (‖yStar - Channel.posteriorMean prior u x‖ ^ 2 + Matrix.trace (Posterior.channelCovarianceMatrix prior u x)))).le
  have hcancel : Real.exp (Real.sqrt a * ⟪g, yStar - Channel.posteriorMean prior u x⟫ +
      a / 2 * (‖yStar - Channel.posteriorMean prior u x‖ ^ 2 + Matrix.trace (Posterior.channelCovarianceMatrix prior u x))) *
    Real.exp (-Real.sqrt a * ⟪g, yStar - Channel.posteriorMean prior u x⟫ -
      a / 2 * (‖yStar - Channel.posteriorMean prior u x‖ ^ 2 + Matrix.trace (Posterior.channelCovarianceMatrix prior u x))) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  rw [← mul_assoc, mul_comm (Real.exp _) (queryGaussianDensity a x yStar (estimateQuery a x yStar g)),
    mul_assoc, hcancel, mul_one] at hscale
  exact hscale

omit [Fintype ι] in
/-- The source displacement remains in the fixed-data Gaussian mean. -/
theorem estimateQuery_displaced_nominal (a : ℝ) (ha : 0 < a) (x Δ β g : E) :
    estimateQuery a (x + Δ) β g = estimateQuery a x (β + a⁻¹ • Δ) g := by
  unfold estimateQuery
  simp only [smul_add, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  abel

/-- Exact source fluctuation in the likelihood comparison. -/
def queryComparisonShift (a : ℝ) (Δ β m : E) : E :=
  (Real.sqrt a)⁻¹ • Δ + Real.sqrt a • (β - m)

omit [Fintype ι] in
theorem queryComparisonShift_eq (a : ℝ) (ha : 0 < a) (Δ β m : E) :
    queryComparisonShift a Δ β m = Real.sqrt a • (β + a⁻¹ • Δ - m) := by
  unfold queryComparisonShift
  have hs : Real.sqrt a * a⁻¹ = (Real.sqrt a)⁻¹ := by
    have ht := Real.sq_sqrt ha.le
    field_simp [ha.ne', (Real.sqrt_pos.mpr ha).ne']
    nlinarith
  simp only [smul_sub, smul_add, smul_smul, hs]
  module

/-- The actual displaced query satisfies the source Gaussian-mixture bound. -/
theorem displaced_queryGaussianDensity_le_localizationDensity
    (prior : Measure E) [IsProbabilityMeasure prior] (u a : ℝ) (ha : 0 < a)
    (x Δ β g : E) :
    queryGaussianDensity a x (β + a⁻¹ • Δ) (estimateQuery a (x + Δ) β g) ≤
      Real.exp (⟪g, queryComparisonShift a Δ β (Channel.posteriorMean prior u x)⟫ +
        ‖queryComparisonShift a Δ β (Channel.posteriorMean prior u x)‖ ^ 2 / 2 +
        a / 2 * Matrix.trace (Posterior.channelCovarianceMatrix prior u x)) *
      localizationDensity prior u a x (estimateQuery a (x + Δ) β g) := by
  rw [estimateQuery_displaced_nominal a ha]
  have h := queryGaussianDensity_le_localizationDensity prior u a ha x (β + a⁻¹ • Δ) g
  rw [queryComparisonShift_eq a ha, inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt ha.le]
  have he : Real.sqrt a * ⟪g, β + a⁻¹ • Δ - Channel.posteriorMean prior u x⟫ +
      a * ‖β + a⁻¹ • Δ - Channel.posteriorMean prior u x‖ ^ 2 / 2 +
      a / 2 * Matrix.trace (Posterior.channelCovarianceMatrix prior u x) =
      Real.sqrt a * ⟪g, β + a⁻¹ • Δ - Channel.posteriorMean prior u x⟫ +
      a / 2 * (‖β + a⁻¹ • Δ - Channel.posteriorMean prior u x‖ ^ 2 +
        Matrix.trace (Posterior.channelCovarianceMatrix prior u x)) := by ring
  rw [he]
  exact h

end SqrtDiffusion.Oracle
