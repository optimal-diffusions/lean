import SqrtDiffusion.Posterior.InterpolationBounds
import SqrtDiffusion.Posterior.NormalizedTilt

/-!
# Integrated finite-family complex interpolation

The inputs are real measurable logs with integrable logarithms and normalized
exponentials under an actual probability measure. This module does not identify
these densities with Radon--Nikodym derivatives or their log-integral deficits
with KL divergence. No holomorphic or covariance conclusion is asserted.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace SqrtDiffusion.Posterior

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The reverse log-integral deficit; its KL interpretation requires a separate adapter. -/
def logIntegralDeficit (μ : Measure Ω) (ℓ : Ω → ℝ) : ℝ := -(∫ x, ℓ x ∂μ)

/-- The finite complex log-likelihood exponent. -/
def interpolationExponent (s : Finset ι) (σ : ι → ℂ) (ℓ : ι → Ω → ℝ) (x : Ω) : ℂ :=
  ∑ i ∈ s, σ i * (ℓ i x : ℂ)

/-- The unnormalized interpolated likelihood weight. -/
def interpolationWeight (s : Finset ι) (σ : ι → ℂ) (ℓ : ι → Ω → ℝ) (x : Ω) : ℂ :=
  Complex.exp (interpolationExponent s σ ℓ x)

/-- An exponential integral equal to one cannot be a nonintegrable zero default. -/
theorem integrable_exp_of_integral_eq_one {ℓ : Ω → ℝ}
    (hnorm : (∫ x, Real.exp (ℓ x) ∂μ) = 1) :
    Integrable (fun x => Real.exp (ℓ x)) μ := by
  apply Integrable.of_integral_ne_zero
  rw [hnorm]
  norm_num

variable [IsProbabilityMeasure μ]

/-- The exponential remainder is genuinely integrable under the density-level hypotheses. -/
theorem integrable_log_exp_remainder {ℓ : Ω → ℝ} (hℓ : Integrable ℓ μ)
    (hnorm : (∫ x, Real.exp (ℓ x) ∂μ) = 1) :
    Integrable (fun x => Real.exp (ℓ x) - 1 - ℓ x) μ :=
  ((integrable_exp_of_integral_eq_one hnorm).sub (integrable_const _)).sub hℓ

/-- Integrating the exponential remainder gives the reverse log-integral deficit. -/
theorem integral_log_exp_remainder {ℓ : Ω → ℝ} (hℓ : Integrable ℓ μ)
    (hnorm : (∫ x, Real.exp (ℓ x) ∂μ) = 1) :
    (∫ x, Real.exp (ℓ x) - 1 - ℓ x ∂μ) = logIntegralDeficit μ ℓ := by
  rw [integral_sub (f := fun x => Real.exp (ℓ x) - 1) (g := ℓ)
    ((integrable_exp_of_integral_eq_one hnorm).sub (integrable_const (1 : ℝ))) hℓ,
    integral_sub (f := fun x => Real.exp (ℓ x)) (g := fun _ => (1 : ℝ))
      (integrable_exp_of_integral_eq_one hnorm) (integrable_const _), hnorm]
  simp [logIntegralDeficit]

/-- Nonnegativity is derived from normalization and integrability, not assumed as KL data. -/
theorem logIntegralDeficit_nonneg {ℓ : Ω → ℝ} (hℓ : Integrable ℓ μ)
    (hnorm : (∫ x, Real.exp (ℓ x) ∂μ) = 1) :
    0 ≤ logIntegralDeficit μ ℓ := by
  rw [← integral_log_exp_remainder hℓ hnorm]
  apply integral_nonneg
  intro x
  change (0 : ℝ) ≤ Real.exp (ℓ x) - 1 - ℓ x
  linarith [Real.add_one_le_exp (ℓ x)]

theorem measurable_interpolationExponent (s : Finset ι) (σ : ι → ℂ)
    (ℓ : ι → Ω → ℝ) (hℓ : ∀ i ∈ s, Measurable (ℓ i)) :
    Measurable (interpolationExponent s σ ℓ) := by
  unfold interpolationExponent
  exact Finset.measurable_sum s (fun i hi => measurable_const.mul (hℓ i hi).complex_ofReal)

theorem measurable_interpolationWeight (s : Finset ι) (σ : ι → ℂ)
    (ℓ : ι → Ω → ℝ) (hℓ : ∀ i ∈ s, Measurable (ℓ i)) :
    Measurable (interpolationWeight s σ ℓ) :=
  Complex.continuous_exp.measurable.comp (measurable_interpolationExponent s σ ℓ hℓ)

omit [IsProbabilityMeasure μ] in
/-- The finite exponent is integrable when its real logarithms are integrable. -/
theorem integrable_interpolationExponent (s : Finset ι) (σ : ι → ℂ)
    (ℓ : ι → Ω → ℝ) (hℓ : ∀ i ∈ s, Integrable (ℓ i) μ) :
    Integrable (interpolationExponent s σ ℓ) μ := by
  unfold interpolationExponent
  exact integrable_finsetSum _ (fun i hi => (hℓ i hi).ofReal.const_mul (σ i))

omit [IsProbabilityMeasure μ] in
/-- The exponent integral is expressed using the actual reverse log-integral deficits. -/
theorem integral_interpolationExponent (s : Finset ι) (σ : ι → ℂ)
    (ℓ : ι → Ω → ℝ) (hℓ : ∀ i ∈ s, Integrable (ℓ i) μ) :
    (∫ x, interpolationExponent s σ ℓ x ∂μ) =
      -(∑ i ∈ s, σ i * (logIntegralDeficit μ (ℓ i) : ℂ)) := by
  unfold interpolationExponent
  rw [integral_finsetSum s (f := fun i x => σ i * (ℓ i x : ℂ))
    (fun i hi => (hℓ i hi).ofReal.const_mul (σ i))]
  simp only [integral_const_mul, integral_complex_ofReal, logIntegralDeficit,
    Complex.ofReal_neg, mul_neg, Finset.sum_neg_distrib, neg_neg]

/-- Square-integrability follows from the positive finite-family domination. -/
theorem memLp_interpolationWeight_two (s : Finset ι) (σ : ι → ℂ) (ℓ : ι → Ω → ℝ)
    (hmeas : ∀ i ∈ s, Measurable (ℓ i))
    (hnorm : ∀ i ∈ s, (∫ x, Real.exp (ℓ i x) ∂μ) = 1)
    (hre : ∀ i ∈ s, 0 ≤ (σ i).re) (hcap : 2 * ∑ i ∈ s, (σ i).re ≤ 1) :
    MemLp (interpolationWeight s σ ℓ) 2 μ := by
  have hA := measurable_interpolationWeight s σ ℓ hmeas
  have hsum : Integrable (fun x => ∑ i ∈ s, (σ i).re * Real.exp (ℓ i x)) μ :=
    integrable_finsetSum _ (fun i hi =>
      (integrable_exp_of_integral_eq_one (hnorm i hi)).const_mul _)
  have hdom : Integrable (fun x => 1 - 2 * ∑ i ∈ s, (σ i).re +
      2 * ∑ i ∈ s, (σ i).re * Real.exp (ℓ i x)) μ :=
    (integrable_const _).add (hsum.const_mul 2)
  have hsquare : Integrable (fun x => ‖interpolationWeight s σ ℓ x‖ ^ 2) μ := by
    apply hdom.mono' (hA.norm.pow_const 2).aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact complex_exp_sum_norm_sq_le s σ (fun i => ℓ i x) hre hcap
  apply (integrable_norm_rpow_iff hA.aestronglyMeasurable
    (p := (2 : ENNReal)) (by norm_num) (by norm_num)).mp
  simpa using hsquare

/-- In particular, the perturbation from one belongs to genuine L². -/
theorem memLp_interpolationWeight_sub_one_two (s : Finset ι) (σ : ι → ℂ)
    (ℓ : ι → Ω → ℝ) (hmeas : ∀ i ∈ s, Measurable (ℓ i))
    (hnorm : ∀ i ∈ s, (∫ x, Real.exp (ℓ i x) ∂μ) = 1)
    (hre : ∀ i ∈ s, 0 ≤ (σ i).re) (hcap : 2 * ∑ i ∈ s, (σ i).re ≤ 1) :
    MemLp (fun x => interpolationWeight s σ ℓ x - 1) 2 μ :=
  (memLp_interpolationWeight_two s σ ℓ hmeas hnorm hre hcap).sub (memLp_const (1 : ℂ))

/-- The sum of scalar exponential remainders integrates to the total log deficit. -/
theorem integral_sum_log_exp_remainder (s : Finset ι) (ℓ : ι → Ω → ℝ)
    (hℓ : ∀ i ∈ s, Integrable (ℓ i) μ)
    (hnorm : ∀ i ∈ s, (∫ x, Real.exp (ℓ i x) ∂μ) = 1) :
    (∫ x, ∑ i ∈ s, (Real.exp (ℓ i x) - 1 - ℓ i x) ∂μ) =
      ∑ i ∈ s, logIntegralDeficit μ (ℓ i) := by
  rw [integral_finsetSum s (fun i hi => integrable_log_exp_remainder (hℓ i hi) (hnorm i hi))]
  exact Finset.sum_congr rfl (fun i hi => integral_log_exp_remainder (hℓ i hi) (hnorm i hi))

/-- The actual integrated complex remainder is the centered partition error. -/
theorem integral_interpolation_remainder (s : Finset ι) (σ : ι → ℂ)
    (ℓ : ι → Ω → ℝ) (hℓ : ∀ i ∈ s, Integrable (ℓ i) μ)
    (hA : Integrable (interpolationWeight s σ ℓ) μ) :
    (∫ x, interpolationWeight s σ ℓ x - 1 - interpolationExponent s σ ℓ x ∂μ) =
      partition μ (interpolationWeight s σ ℓ) - 1 +
        ∑ i ∈ s, σ i * (logIntegralDeficit μ (ℓ i) : ℂ) := by
  rw [integral_sub (f := fun x => interpolationWeight s σ ℓ x - 1)
    (g := interpolationExponent s σ ℓ)
    (hA.sub (integrable_const (1 : ℂ))) (integrable_interpolationExponent s σ ℓ hℓ),
    integral_sub (f := interpolationWeight s σ ℓ) (g := fun _ => (1 : ℂ))
      hA (integrable_const _), integral_interpolationExponent s σ ℓ hℓ]
  simp [partition]

/-- The two unnormalized interpolation errors are controlled by the actual log deficits. -/
theorem integral_interpolation_remainders (s : Finset ι) (σ : ι → ℂ)
    (ℓ : ι → Ω → ℝ) (hmeas : ∀ i ∈ s, Measurable (ℓ i))
    (hℓ : ∀ i ∈ s, Integrable (ℓ i) μ)
    (hnorm : ∀ i ∈ s, (∫ x, Real.exp (ℓ i x) ∂μ) = 1)
    (K : ℝ) (hK : 0 ≤ K) (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hcap : 2 * ∑ i ∈ s, (σ i).re ≤ 1) :
    ‖partition μ (interpolationWeight s σ ℓ) - 1 +
      ∑ i ∈ s, σ i * (logIntegralDeficit μ (ℓ i) : ℂ)‖ +
      (∫ x, ‖interpolationWeight s σ ℓ x - 1‖ ^ 2 ∂μ) ≤
        interpolationRemainderConstant K * (∑ i ∈ s, (σ i).re) *
          ∑ i ∈ s, logIntegralDeficit μ (ℓ i) := by
  have hL2 := memLp_interpolationWeight_sub_one_two s σ ℓ hmeas hnorm hre hcap
  have hA := integrable_of_memLp_sub_one hL2
  have hRem : Integrable
      (fun x => interpolationWeight s σ ℓ x - 1 - interpolationExponent s σ ℓ x) μ :=
    (hA.sub (integrable_const (1 : ℂ))).sub (integrable_interpolationExponent s σ ℓ hℓ)
  have hSquare : Integrable (fun x => ‖interpolationWeight s σ ℓ x - 1‖ ^ 2) μ :=
    hL2.integrable_norm_pow (by norm_num)
  have hRsum : Integrable (fun x => ∑ i ∈ s, (Real.exp (ℓ i x) - 1 - ℓ i x)) μ :=
    integrable_finsetSum _ (fun i hi => integrable_log_exp_remainder (hℓ i hi) (hnorm i hi))
  have hBound := integral_mono (hRem.norm.add hSquare)
    (hRsum.const_mul (interpolationRemainderConstant K * ∑ i ∈ s, (σ i).re))
    (fun x => interpolation_remainders s σ (fun i => ℓ i x) K hK hre him hcap)
  simp only [Pi.add_apply] at hBound
  rw [integral_add hRem.norm hSquare, integral_const_mul,
    integral_sum_log_exp_remainder s ℓ hℓ hnorm] at hBound
  rw [← integral_interpolation_remainder s σ ℓ hℓ hA]
  exact (add_le_add (norm_integral_le_integral_norm _) le_rfl).trans hBound

/-- The weighted linear log-deficit term has a dimension- and degree-independent bound. -/
theorem norm_sum_mul_logIntegralDeficit_le (s : Finset ι) (σ : ι → ℂ)
    (ℓ : ι → Ω → ℝ) (hℓ : ∀ i ∈ s, Integrable (ℓ i) μ)
    (hnorm : ∀ i ∈ s, (∫ x, Real.exp (ℓ i x) ∂μ) = 1)
    (K : ℝ) (hK : 0 ≤ K) (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re) :
    ‖∑ i ∈ s, σ i * (logIntegralDeficit μ (ℓ i) : ℂ)‖ ≤
      (1 + K) * (∑ i ∈ s, (σ i).re) * ∑ i ∈ s, logIntegralDeficit μ (ℓ i) := by
  have hj (i : ι) (hi : i ∈ s) := logIntegralDeficit_nonneg (hℓ i hi) (hnorm i hi)
  have hsum := norm_sum_mul_real_le s σ (fun i => logIntegralDeficit μ (ℓ i)) K hre him
  have heq : (∑ i ∈ s, (σ i).re * |logIntegralDeficit μ (ℓ i)|) =
      ∑ i ∈ s, (σ i).re * logIntegralDeficit μ (ℓ i) := by
    exact Finset.sum_congr rfl (fun i hi => by rw [abs_of_nonneg (hj i hi)])
  rw [heq] at hsum
  have hweights : (∑ i ∈ s, (σ i).re * logIntegralDeficit μ (ℓ i)) ≤
      (∑ i ∈ s, (σ i).re) * ∑ i ∈ s, logIntegralDeficit μ (ℓ i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_right (Finset.single_le_sum hre hi) (hj i hi))
  exact hsum.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hweights (by linarith : 0 ≤ 1 + K))

/-- The integrated squared likelihood perturbation bound extracted from the combined estimate. -/
theorem integral_sq_norm_interpolationWeight_sub_one_le (s : Finset ι) (σ : ι → ℂ)
    (ℓ : ι → Ω → ℝ) (hmeas : ∀ i ∈ s, Measurable (ℓ i))
    (hℓ : ∀ i ∈ s, Integrable (ℓ i) μ)
    (hnorm : ∀ i ∈ s, (∫ x, Real.exp (ℓ i x) ∂μ) = 1)
    (K : ℝ) (hK : 0 ≤ K) (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hcap : 2 * ∑ i ∈ s, (σ i).re ≤ 1) :
    (∫ x, ‖interpolationWeight s σ ℓ x - 1‖ ^ 2 ∂μ) ≤
      interpolationRemainderConstant K * (∑ i ∈ s, (σ i).re) *
        ∑ i ∈ s, logIntegralDeficit μ (ℓ i) := by
  have h := integral_interpolation_remainders s σ ℓ hmeas hℓ hnorm K hK hre him hcap
  have hn := norm_nonneg (partition μ (interpolationWeight s σ ℓ) - 1 +
    ∑ i ∈ s, σ i * (logIntegralDeficit μ (ℓ i) : ℂ))
  linarith

/-- The remainder and linear-term constants needed for partition proximity. -/
def interpolationPartitionConstant (K : ℝ) : ℝ := interpolationRemainderConstant K + 1 + K

/-- The actual interpolation partition is near one at the linear log-deficit scale. -/
theorem norm_partition_interpolationWeight_sub_one_le (s : Finset ι) (σ : ι → ℂ)
    (ℓ : ι → Ω → ℝ) (hmeas : ∀ i ∈ s, Measurable (ℓ i))
    (hℓ : ∀ i ∈ s, Integrable (ℓ i) μ)
    (hnorm : ∀ i ∈ s, (∫ x, Real.exp (ℓ i x) ∂μ) = 1)
    (K : ℝ) (hK : 0 ≤ K) (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hcap : 2 * ∑ i ∈ s, (σ i).re ≤ 1) :
    ‖partition μ (interpolationWeight s σ ℓ) - 1‖ ≤
      interpolationPartitionConstant K * (∑ i ∈ s, (σ i).re) *
        ∑ i ∈ s, logIntegralDeficit μ (ℓ i) := by
  have h := integral_interpolation_remainders s σ ℓ hmeas hℓ hnorm K hK hre him hcap
  have hsq : 0 ≤ ∫ x, ‖interpolationWeight s σ ℓ x - 1‖ ^ 2 ∂μ :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hcenter : ‖partition μ (interpolationWeight s σ ℓ) - 1 +
      ∑ i ∈ s, σ i * (logIntegralDeficit μ (ℓ i) : ℂ)‖ ≤
        interpolationRemainderConstant K * (∑ i ∈ s, (σ i).re) *
          ∑ i ∈ s, logIntegralDeficit μ (ℓ i) := by linarith
  have hlinear := norm_sum_mul_logIntegralDeficit_le s σ ℓ hℓ hnorm K hK hre him
  have htri := norm_sub_le
    (partition μ (interpolationWeight s σ ℓ) - 1 +
      ∑ i ∈ s, σ i * (logIntegralDeficit μ (ℓ i) : ℂ))
    (∑ i ∈ s, σ i * (logIntegralDeficit μ (ℓ i) : ℂ))
  simp only [add_sub_cancel_right] at htri
  apply htri.trans
  apply (add_le_add hcenter hlinear).trans
  unfold interpolationPartitionConstant
  ring_nf
  exact le_rfl

/-- Explicit smallness excludes cancellation of the actual partition. -/
theorem interpolation_partition_control (s : Finset ι) (σ : ι → ℂ)
    (ℓ : ι → Ω → ℝ) (hmeas : ∀ i ∈ s, Measurable (ℓ i))
    (hℓ : ∀ i ∈ s, Integrable (ℓ i) μ)
    (hnorm : ∀ i ∈ s, (∫ x, Real.exp (ℓ i x) ∂μ) = 1)
    (K : ℝ) (hK : 0 ≤ K) (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hcap : 2 * ∑ i ∈ s, (σ i).re ≤ 1)
    (hsmall : interpolationPartitionConstant K * (∑ i ∈ s, (σ i).re) *
      (∑ i ∈ s, logIntegralDeficit μ (ℓ i)) ≤ 1 / 2) :
    1 / 2 ≤ ‖partition μ (interpolationWeight s σ ℓ)‖ ∧
      partition μ (interpolationWeight s σ ℓ) ≠ 0 := by
  have hp := (norm_partition_interpolationWeight_sub_one_le
    s σ ℓ hmeas hℓ hnorm K hK hre him hcap).trans hsmall
  have htri := norm_sub_norm_le (1 : ℂ) (partition μ (interpolationWeight s σ ℓ))
  rw [norm_sub_rev, norm_one] at htri
  have hhalf : 1 / 2 ≤ ‖partition μ (interpolationWeight s σ ℓ)‖ := by linarith
  refine ⟨hhalf, ?_⟩
  intro hzero
  rw [hzero, norm_zero] at hhalf
  norm_num at hhalf

/-- The normalized interpolated weight has integral one after proved nonvanishing. -/
theorem integral_normalized_interpolationWeight (s : Finset ι) (σ : ι → ℂ)
    (ℓ : ι → Ω → ℝ) (hmeas : ∀ i ∈ s, Measurable (ℓ i))
    (hℓ : ∀ i ∈ s, Integrable (ℓ i) μ)
    (hnorm : ∀ i ∈ s, (∫ x, Real.exp (ℓ i x) ∂μ) = 1)
    (K : ℝ) (hK : 0 ≤ K) (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hcap : 2 * ∑ i ∈ s, (σ i).re ≤ 1)
    (hsmall : interpolationPartitionConstant K * (∑ i ∈ s, (σ i).re) *
      (∑ i ∈ s, logIntegralDeficit μ (ℓ i)) ≤ 1 / 2) :
    (∫ x, normalizedDensity μ (interpolationWeight s σ ℓ) x ∂μ) = 1 :=
  integral_normalizedDensity
    (interpolation_partition_control s σ ℓ hmeas hℓ hnorm K hK hre him hcap hsmall).2

/-- The normalized L² estimate, using the variance identity and the proved partition bound. -/
theorem integral_sq_norm_normalized_interpolationWeight_sub_one_le (s : Finset ι)
    (σ : ι → ℂ) (ℓ : ι → Ω → ℝ) (hmeas : ∀ i ∈ s, Measurable (ℓ i))
    (hℓ : ∀ i ∈ s, Integrable (ℓ i) μ)
    (hnorm : ∀ i ∈ s, (∫ x, Real.exp (ℓ i x) ∂μ) = 1)
    (K : ℝ) (hK : 0 ≤ K) (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hcap : 2 * ∑ i ∈ s, (σ i).re ≤ 1)
    (hsmall : interpolationPartitionConstant K * (∑ i ∈ s, (σ i).re) *
      (∑ i ∈ s, logIntegralDeficit μ (ℓ i)) ≤ 1 / 2) :
    (∫ x, ‖normalizedDensity μ (interpolationWeight s σ ℓ) x - 1‖ ^ 2 ∂μ) ≤
      4 * interpolationRemainderConstant K * (∑ i ∈ s, (σ i).re) *
        ∑ i ∈ s, logIntegralDeficit μ (ℓ i) := by
  have hL2 := memLp_interpolationWeight_sub_one_two s σ ℓ hmeas hnorm hre hcap
  obtain ⟨hhalf, hZ⟩ :=
    interpolation_partition_control s σ ℓ hmeas hℓ hnorm K hK hre him hcap hsmall
  have hi : ‖partition μ (interpolationWeight s σ ℓ)‖⁻¹ ≤ 2 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hhalf
    simpa using h
  have hi2 : (‖partition μ (interpolationWeight s σ ℓ)‖⁻¹) ^ 2 ≤ 4 := by
    have h := pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hi 2
    norm_num at h ⊢
    exact h
  have herror := integral_sq_norm_interpolationWeight_sub_one_le
    s σ ℓ hmeas hℓ hnorm K hK hre him hcap
  simp_rw [normalizedDensity_sub_one hZ, norm_div, div_pow]
  rw [integral_div]
  calc
    _ ≤ (∫ x, ‖interpolationWeight s σ ℓ x - 1‖ ^ 2 ∂μ) /
        ‖partition μ (interpolationWeight s σ ℓ)‖ ^ 2 :=
      div_le_div_of_nonneg_right (integral_norm_sub_partition_sq_le hL2) (sq_nonneg _)
    _ = (∫ x, ‖interpolationWeight s σ ℓ x - 1‖ ^ 2 ∂μ) *
        (‖partition μ (interpolationWeight s σ ℓ)‖⁻¹) ^ 2 := by
      rw [div_eq_mul_inv, inv_pow]
    _ ≤ (∫ x, ‖interpolationWeight s σ ℓ x - 1‖ ^ 2 ∂μ) * 4 :=
      mul_le_mul_of_nonneg_left hi2 (integral_nonneg (fun _ => sq_nonneg _))
    _ ≤ (interpolationRemainderConstant K * (∑ i ∈ s, (σ i).re) *
        ∑ i ∈ s, logIntegralDeficit μ (ℓ i)) * 4 :=
      mul_le_mul_of_nonneg_right herror (by norm_num)
    _ = _ := by ring

/-- Both positive pointwise dominations with the actual, proved-nonzero partition. -/
theorem normalized_interpolationWeight_domination (s : Finset ι) (σ : ι → ℂ)
    (ℓ : ι → Ω → ℝ) (hmeas : ∀ i ∈ s, Measurable (ℓ i))
    (hℓ : ∀ i ∈ s, Integrable (ℓ i) μ)
    (hnorm : ∀ i ∈ s, (∫ x, Real.exp (ℓ i x) ∂μ) = 1)
    (K : ℝ) (hK : 0 ≤ K) (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hcap : 2 * ∑ i ∈ s, (σ i).re ≤ 1)
    (hsmall : interpolationPartitionConstant K * (∑ i ∈ s, (σ i).re) *
      (∑ i ∈ s, logIntegralDeficit μ (ℓ i)) ≤ 1 / 2) (x : Ω) :
    ‖normalizedDensity μ (interpolationWeight s σ ℓ) x‖ ≤
        2 * (1 - ∑ i ∈ s, (σ i).re + ∑ i ∈ s, (σ i).re * Real.exp (ℓ i x)) ∧
      ‖normalizedDensity μ (interpolationWeight s σ ℓ) x‖ ^ 2 ≤
        4 * (1 - 2 * ∑ i ∈ s, (σ i).re +
          2 * ∑ i ∈ s, (σ i).re * Real.exp (ℓ i x)) := by
  have hhalf :=
    (interpolation_partition_control s σ ℓ hmeas hℓ hnorm K hK hre him hcap hsmall).1
  have hbar : 0 ≤ ∑ i ∈ s, (σ i).re := Finset.sum_nonneg hre
  exact ⟨normalized_complex_exp_sum_norm_le s σ (fun i => ℓ i x)
      (partition μ (interpolationWeight s σ ℓ)) hre (by linarith) hhalf,
    normalized_complex_exp_sum_norm_sq_le s σ (fun i => ℓ i x)
      (partition μ (interpolationWeight s σ ℓ)) hre hcap hhalf⟩

/-- The normalized perturbation is genuinely L², even before imposing smallness. -/
theorem memLp_normalized_interpolationWeight_sub_one_two (s : Finset ι) (σ : ι → ℂ)
    (ℓ : ι → Ω → ℝ) (hmeas : ∀ i ∈ s, Measurable (ℓ i))
    (hnorm : ∀ i ∈ s, (∫ x, Real.exp (ℓ i x) ∂μ) = 1)
    (hre : ∀ i ∈ s, 0 ≤ (σ i).re) (hcap : 2 * ∑ i ∈ s, (σ i).re ≤ 1) :
    MemLp (fun x => normalizedDensity μ (interpolationWeight s σ ℓ) x - 1) 2 μ :=
  (memLp_normalizedDensity (memLp_interpolationWeight_two s σ ℓ hmeas hnorm hre hcap)).sub
    (memLp_const (1 : ℂ))

omit [MeasurableSpace Ω] in
/-- Zero total real mass forces the weight to be one, including empty families. -/
theorem interpolationWeight_of_zero_mass (s : Finset ι) (σ : ι → ℂ)
    (ℓ : ι → Ω → ℝ) (K : ℝ) (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hzero : ∑ i ∈ s, (σ i).re = 0) :
    interpolationWeight s σ ℓ = fun _ => 1 := by
  have hα := (Finset.sum_eq_zero_iff_of_nonneg hre).mp hzero
  have hσ (i : ι) (hi : i ∈ s) : σ i = 0 := by
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa only [hα i hi, mul_zero] using norm_le_sector (hre i hi) (him i hi)
  ext x
  unfold interpolationWeight interpolationExponent
  rw [Finset.sum_eq_zero (fun i hi => by rw [hσ i hi]; simp), Complex.exp_zero]

end SqrtDiffusion.Posterior
