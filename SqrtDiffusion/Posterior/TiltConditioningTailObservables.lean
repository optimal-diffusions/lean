import SqrtDiffusion.Posterior.TiltConditioningGaussianTail

/-! # Actual denominator, vector, and residual-projection discarded likelihoods -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem tiltConditioning_momentFactor_root (p q c : ℝ) (hp : 0 < p) (hq : 0 ≤ q) (hc : 0 < c) :
    momentFactor (q * p) (c / 4) ^ (1 / p) = (4 * q * p / c) ^ q := by
  unfold momentFactor
  rw [← Real.rpow_mul (by positivity : 0 ≤ q * p / (c / 4))]
  congr 1
  · field_simp
  · field_simp

/-- The discarded partition has an actual Gaussian Lp bound. -/
theorem tiltConditioning_partition_tail_memLp_bound
    (t p c K R : ℝ) (hp : 2 ≤ p) (hc : 0 < c) (hR : 0 ≤ R)
    (hsmall : t ^ 2 * p ^ 2 ≤ c / 8) (β r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K) :
    MemLp (fun g => ∫ ω in (tiltConditioningSet r U R)ᶜ,
      tiltConditioningLikelihoodWeight t β g (U ω) ∂μ) (ENNReal.ofReal p)
      (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => ∫ ω in (tiltConditioningSet r U R)ᶜ,
      tiltConditioningLikelihoodWeight t β g (U ω) ∂μ) (ENNReal.ofReal p)
      (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (Real.exp (K - c * R ^ 2 / 2 + 2 * t ^ 4 * p * ‖β‖ ^ 2 / c)) := by
  simpa [smul_eq_mul, momentFactor] using
    tiltConditioning_observable_tail_memLp_bound t p c 0 K R hp hc (by norm_num) hR hsmall
      β r U hU (fun _ => (1 : ℝ)) measurable_const (by intro ω; simp) hexp hK

/-- The discarded vector numerator is dimension-free and genuinely belongs to Lp. -/
theorem tiltConditioning_vector_tail_memLp_bound
    (t p c K R : ℝ) (hp : 2 ≤ p) (hc : 0 < c) (hR : 0 ≤ R)
    (hsmall : t ^ 2 * p ^ 2 ≤ c / 8) (β r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K) :
    MemLp (fun g => ∫ ω in (tiltConditioningSet r U R)ᶜ,
      tiltConditioningLikelihoodWeight t β g (U ω) • U ω ∂μ) (ENNReal.ofReal p)
      (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => ∫ ω in (tiltConditioningSet r U R)ᶜ,
      tiltConditioningLikelihoodWeight t β g (U ω) • U ω ∂μ) (ENNReal.ofReal p)
      (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (Real.sqrt (2 * p / c) *
        Real.exp (K - c * R ^ 2 / 2 + 2 * t ^ 4 * p * ‖β‖ ^ 2 / c)) := by
  have ho (ω : Ω) : ‖U ω‖ ≤ eulerTiltStatistic r (U ω) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have h := Real.sqrt_le_sqrt (show ‖U ω‖ ^ 2 ≤ eulerTiltStatistic r (U ω) from le_add_of_nonneg_right (abs_nonneg _))
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using h
  have h := tiltConditioning_observable_tail_memLp_bound t p c (1 / 2) K R hp hc (by norm_num)
    hR hsmall β r U hU U hU ho hexp hK
  rw [tiltConditioning_momentFactor_root p (1 / 2) c (by linarith) (by norm_num) hc,
    show 4 * (1 / 2 : ℝ) * p / c = 2 * p / c by ring, ← Real.sqrt_eq_rpow] at h
  exact h

/-- The denoising-residual projection tail is controlled directly, without its norm. -/
theorem tiltConditioning_residual_tail_memLp_bound
    (t p c K R : ℝ) (hp : 2 ≤ p) (hc : 0 < c) (hR : 0 ≤ R)
    (hsmall : t ^ 2 * p ^ 2 ≤ c / 8) (β r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K) :
    MemLp (fun g => ∫ ω in (tiltConditioningSet r U R)ᶜ,
      tiltConditioningLikelihoodWeight t β g (U ω) * ⟪r, U ω⟫ ∂μ) (ENNReal.ofReal p)
      (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => ∫ ω in (tiltConditioningSet r U R)ᶜ,
      tiltConditioningLikelihoodWeight t β g (U ω) * ⟪r, U ω⟫ ∂μ) (ENNReal.ofReal p)
      (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (4 * p / c *
        Real.exp (K - c * R ^ 2 / 2 + 2 * t ^ 4 * p * ‖β‖ ^ 2 / c)) := by
  have ho (ω : Ω) : ‖⟪r, U ω⟫‖ ≤ eulerTiltStatistic r (U ω) ^ (1 : ℝ) := by
    rw [Real.norm_eq_abs, Real.rpow_one]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have h := tiltConditioning_observable_tail_memLp_bound t p c 1 K R hp hc (by norm_num)
    hR hsmall β r U hU (fun ω => ⟪r, U ω⟫) (by fun_prop) ho hexp hK
  rw [tiltConditioning_momentFactor_root p 1 c (by linarith) (by norm_num) hc] at h
  simpa [Real.rpow_one, smul_eq_mul] using h

end SqrtDiffusion.Posterior
