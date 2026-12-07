import SqrtDiffusion.Tests.MixedTimeGeometry
import SqrtDiffusion.Oracle.EstimateLikelihood

/-! # Actual signed mixed-time query points and their posterior tilts -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SqrtDiffusion.Tests

variable {ι : Type*} [Fintype ι]

def mixedTimeQueryScale (v a : ℝ) : ℝ := Real.sqrt (v ^ 2 + a)

def mixedTimeQuery (z cache : EuclideanSpace ℝ ι) (v a : ℝ)
    (g : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (mixedTimeQueryScale v a)⁻¹ •
    (v • cachedEulerPoint z cache v + a • cache + Real.sqrt a • g)

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def mixedTimeExactOffset (s : ℝ) (z cache : EuclideanSpace ℝ ι) (v a : ℝ)
    (g : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (mixedTimeQueryScale v a)⁻¹ • Channel.posteriorMean prior
    (s + Real.log (mixedTimeQueryScale v a)) (mixedTimeQuery z cache v a g) - cache

def mixedTimeTiltExponent (s : ℝ) (z cache : EuclideanSpace ℝ ι) (v a : ℝ)
    (g x : EuclideanSpace ℝ ι) : ℝ :=
  Real.sqrt a * ⟪g, baseSignalFluctuation prior s z cache v x⟫ -
    a * ‖baseSignalFluctuation prior s z cache v x‖ ^ 2 / 2 -
    a * ⟪mixedTimeMeanOffset prior s z cache v, baseSignalFluctuation prior s z cache v x⟫

omit [Fintype ι] in
theorem mixedTimeQueryScale_pos {v a : ℝ} (ha : 0 < a) : 0 < mixedTimeQueryScale v a :=
  Real.sqrt_pos.mpr (by nlinarith [sq_nonneg v])

omit [Fintype ι] in
theorem sqrt_mixedTimePrecision {v a : ℝ} (hv : 0 < v) (ha : 0 < a) :
    Real.sqrt (a / v ^ 2) = Real.sqrt a / v := by
  rw [Real.sqrt_div ha.le, Real.sqrt_sq hv.le]

omit [Fintype ι] in
theorem mixedTimeQueryScale_eq {v a : ℝ} (hv : 0 < v) (ha : 0 < a) :
    mixedTimeQueryScale v a = v * Oracle.queryScale (a / v ^ 2) := by
  unfold mixedTimeQueryScale Oracle.queryScale
  have he : 1 + a / v ^ 2 = (v ^ 2 + a) / v ^ 2 := by field_simp
  rw [he, Real.sqrt_div (by nlinarith [sq_nonneg v] : 0 ≤ v ^ 2 + a), Real.sqrt_sq hv.le]
  field_simp

omit [Fintype ι] in
theorem mixedTimeQuery_time (s : ℝ) {v a : ℝ} (hv : 0 < v) (ha : 0 < a) :
    s + Real.log (mixedTimeQueryScale v a) =
      (s + Real.log v) + Real.log (Oracle.queryScale (a / v ^ 2)) := by
  rw [mixedTimeQueryScale_eq hv ha, Real.log_mul hv.ne'
    (Oracle.queryScale_pos (div_pos ha (sq_pos_of_pos hv))).ne']
  ring

omit [Fintype ι] [IsProbabilityMeasure prior] in
theorem mixedTimeQuery_eq_estimateQuery (z cache g : EuclideanSpace ℝ ι)
    {v a : ℝ} (hv : 0 < v) (ha : 0 < a) :
    mixedTimeQuery z cache v a g = Oracle.estimateQuery (a / v ^ 2)
      (cachedEulerPoint z cache v) (v • cache) g := by
  unfold mixedTimeQuery Oracle.estimateQuery
  rw [mixedTimeQueryScale_eq hv ha, mul_inv, sqrt_mixedTimePrecision hv ha]
  ext i
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  field_simp [hv.ne', (Oracle.queryScale_pos (div_pos ha (sq_pos_of_pos hv))).ne']

/-- This is an identity of actual query likelihoods relative to the same nominal posterior. -/
theorem mixedTimeTiltExponent_eq_estimateLikelihood (s : ℝ)
    (z cache g x : EuclideanSpace ℝ ι) {v a : ℝ} (hv : 0 < v) (ha : 0 < a) :
    mixedTimeTiltExponent prior s z cache v a g x =
      Oracle.estimateLikelihoodExponent prior (s + Real.log v) (a / v ^ 2)
        (cachedEulerPoint z cache v) (v • cache) g x := by
  have hβ : v • cache - Channel.posteriorMean prior (s + Real.log v)
      (cachedEulerPoint z cache v) = -v • mixedTimeMeanOffset prior s z cache v := by
    unfold mixedTimeMeanOffset
    rw [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hv.ne']
    module
  unfold mixedTimeTiltExponent Oracle.estimateLikelihoodExponent
  rw [hβ, posteriorFluctuation_eq_smul_baseSignal prior s z cache x hv,
    sqrt_mixedTimePrecision hv ha]
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, norm_smul,
    Real.norm_eq_abs, abs_of_pos hv]
  field_simp
  ring

/-- Actual posterior law identity, not merely a formal exponent comparison. -/
theorem posterior_mixedTimeQuery_eq_tilted (s : ℝ) (z cache g : EuclideanSpace ℝ ι)
    {v a : ℝ} (hv : 0 < v) (ha : 0 < a) :
    Channel.posterior prior (s + Real.log (mixedTimeQueryScale v a)) (mixedTimeQuery z cache v a g) =
      (Channel.posterior prior (s + Real.log v) (cachedEulerPoint z cache v)).tilted
        (mixedTimeTiltExponent prior s z cache v a g) := by
  rw [mixedTimeQuery_time s hv ha, mixedTimeQuery_eq_estimateQuery z cache g hv ha]
  have he : mixedTimeTiltExponent prior s z cache v a g =
      Oracle.estimateLikelihoodExponent prior (s + Real.log v) (a / v ^ 2)
        (cachedEulerPoint z cache v) (v • cache) g :=
    funext (fun x => mixedTimeTiltExponent_eq_estimateLikelihood prior s z cache g x hv ha)
  rw [he]
  exact Oracle.posterior_estimate_eq_tilted prior (s + Real.log v) (a / v ^ 2)
      (div_pos ha (sq_pos_of_pos hv)) (cachedEulerPoint z cache v) (v • cache) g

/-- Genuine fixed-data integrability of the actual likelihood. -/
theorem integrable_exp_mixedTimeTiltExponent (s : ℝ) (z cache g : EuclideanSpace ℝ ι)
    {v a : ℝ} (hv : 0 < v) (ha : 0 < a) :
    Integrable (fun x => Real.exp (mixedTimeTiltExponent prior s z cache v a g x))
      (Channel.posterior prior (s + Real.log v) (cachedEulerPoint z cache v)) := by
  simpa only [mixedTimeTiltExponent_eq_estimateLikelihood prior s z cache g _ hv ha] using
    Oracle.integrable_exp_estimateLikelihoodExponent prior (s + Real.log v) (a / v ^ 2)
      (div_pos ha (sq_pos_of_pos hv)) (cachedEulerPoint z cache v) (v • cache) g

/-- Weighted fixed-signal fluctuations are genuinely integrable under the nominal posterior. -/
theorem integrable_mixedTimeTilt_fluctuation (s : ℝ) (z cache g : EuclideanSpace ℝ ι)
    {v a : ℝ} (hv : 0 < v) (ha : 0 < a) :
    Integrable (fun x => Real.exp (mixedTimeTiltExponent prior s z cache v a g x) •
      baseSignalFluctuation prior s z cache v x)
      (Channel.posterior prior (s + Real.log v) (cachedEulerPoint z cache v)) := by
  have hi := (Oracle.integrable_estimateLikelihood_fluctuation prior (s + Real.log v)
    (a / v ^ 2) (div_pos ha (sq_pos_of_pos hv)) (cachedEulerPoint z cache v) (v • cache) g).smul v⁻¹
  change Integrable (fun x => v⁻¹ • (Real.exp
    (Oracle.estimateLikelihoodExponent prior (s + Real.log v) (a / v ^ 2)
      (cachedEulerPoint z cache v) (v • cache) g x) •
    Channel.posteriorFluctuation prior (s + Real.log v) (cachedEulerPoint z cache v) x)) _ at hi
  simpa only [mixedTimeTiltExponent_eq_estimateLikelihood prior s z cache g _ hv ha,
    baseSignalFluctuation_eq_inv_smul prior s z cache _ hv, smul_smul, mul_comm] using hi

/-- Strictly positive normalization with genuine integrability already proved. -/
theorem mixedTime_partition_pos (s : ℝ) (z cache g : EuclideanSpace ℝ ι)
    {v a : ℝ} (hv : 0 < v) (ha : 0 < a) :
    0 < ∫ x, Real.exp (mixedTimeTiltExponent prior s z cache v a g x)
      ∂Channel.posterior prior (s + Real.log v) (cachedEulerPoint z cache v) := by
  have h := Posterior.channelEuler_partition_pos prior (s + Real.log v)
    (Real.log (Oracle.queryScale (a / v ^ 2))) (cachedEulerPoint z cache v)
    (Oracle.likelihoodDisplacement (a / v ^ 2)
      (cachedEulerPoint z cache v - Channel.posteriorMean prior (s + Real.log v) (cachedEulerPoint z cache v))
      (v • cache - Channel.posteriorMean prior (s + Real.log v) (cachedEulerPoint z cache v)) g)
  simp_rw [Oracle.channelEulerTiltExponent_estimate prior _ _ (div_pos ha (sq_pos_of_pos hv))] at h
  simpa only [mixedTimeTiltExponent_eq_estimateLikelihood prior s z cache g _ hv ha] using h

theorem mixedTimeTilt_weight_eq (s : ℝ) (z cache g x : EuclideanSpace ℝ ι)
    {v a : ℝ} (ha : 0 < a) :
    Real.exp (mixedTimeTiltExponent prior s z cache v a g x) =
      Real.exp (a * ⟪-mixedTimeMeanOffset prior s z cache v,
        baseSignalFluctuation prior s z cache v x⟫) *
      Posterior.gaussianExponential (Real.sqrt a) g (baseSignalFluctuation prior s z cache v x) := by
  unfold mixedTimeTiltExponent Posterior.gaussianExponential
  rw [← Real.exp_add, Real.sq_sqrt ha.le]
  simp only [inner_neg_left]
  rw [real_inner_comm (baseSignalFluctuation prior s z cache v x) g]
  congr 1
  ring

/-- Exact posterior mean identity at the actual mixed-time query, for either sign of g. -/
theorem mixedTimeExactOffset_eq_gaussianTiltMean (s : ℝ)
    (z cache g : EuclideanSpace ℝ ι) {v a : ℝ} (hv : 0 < v) (ha : 0 < a) :
    mixedTimeExactOffset prior s z cache v a g = mixedTimeMeanOffset prior s z cache v +
      Posterior.gaussianTiltMean (Channel.posterior prior (s + Real.log v) (cachedEulerPoint z cache v))
        a (Real.sqrt a) (-mixedTimeMeanOffset prior s z cache v)
        (baseSignalFluctuation prior s z cache v) g := by
  have he : mixedTimeExactOffset prior s z cache v a g = mixedTimeMeanOffset prior s z cache v +
      ∫ x, baseSignalFluctuation prior s z cache v x
        ∂Channel.posterior prior (s + Real.log (mixedTimeQueryScale v a)) (mixedTimeQuery z cache v a g) := by
    unfold mixedTimeExactOffset mixedTimeMeanOffset baseSignalFluctuation
    have hi := (Channel.memLp_posterior_nat prior (s + Real.log (mixedTimeQueryScale v a))
      (mixedTimeQuery z cache v a g) 2).integrable (by norm_num)
    have hY : Integrable (fun x : EuclideanSpace ℝ ι => Real.exp s • x)
        (Channel.posterior prior (s + Real.log (mixedTimeQueryScale v a)) (mixedTimeQuery z cache v a g)) :=
      hi.smul (Real.exp s)
    rw [integral_sub hY (integrable_const _), integral_const, probReal_univ,
      one_smul, integral_smul, Channel.posteriorMean_eq_smul_integral,
      Real.exp_add, Real.exp_log (mixedTimeQueryScale_pos ha), smul_smul]
    have hc : (mixedTimeQueryScale v a)⁻¹ * (Real.exp s * mixedTimeQueryScale v a) =
        Real.exp s := by field_simp [(mixedTimeQueryScale_pos ha).ne']
    rw [hc]
    module
  rw [he, posterior_mixedTimeQuery_eq_tilted prior s z cache g hv ha, integral_tilted]
  unfold Posterior.gaussianTiltMean Posterior.gaussianTiltPartition Posterior.gaussianWeightedNumerator
  simp_rw [mixedTimeTilt_weight_eq prior s z cache g _ ha]
  congr 1
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [smul_smul, div_eq_mul_inv, mul_comm]

end SqrtDiffusion.Tests
