import SqrtDiffusion.Posterior.WeightedInterpolationBounds
import SqrtDiffusion.Posterior.InterpolationKL

/-! Integrated interpolation bounds retain weighted actual reverse-KL deficits.
All integrability and KL finiteness are established before using real integrals. -/
noncomputable section
open MeasureTheory InformationTheory
open scoped BigOperators ENNReal
namespace SqrtDiffusion.Posterior
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Integrating the scalar remainder preserves its individual coefficient weight. -/
theorem integral_weighted_log_exp_remainder (s : Finset ι) (α : ι → ℝ) (ℓ : ι → Ω → ℝ)
    (hℓ : ∀ i∈s, Integrable (ℓ i) μ)
    (hnorm : ∀ i∈s, (∫ x, Real.exp (ℓ i x) ∂μ)=1) :
    (∫ x, ∑ i∈s, α i*(Real.exp (ℓ i x)-1-ℓ i x) ∂μ)=
      ∑ i∈s, α i*logIntegralDeficit μ (ℓ i) := by
  rw [integral_finsetSum s (fun i hi =>
    (integrable_log_exp_remainder (hℓ i hi) (hnorm i hi)).const_mul (α i))]
  exact Finset.sum_congr rfl (fun i hi => by
    rw [integral_const_mul,integral_log_exp_remainder (hℓ i hi) (hnorm i hi)])

/-- Both genuine integrated errors retain the weighted reverse log deficits. -/
theorem integral_interpolation_remainders_weighted (s : Finset ι) (σ : ι → ℂ)
    (ℓ : ι → Ω → ℝ) (hmeas : ∀ i∈s, Measurable (ℓ i))
    (hℓ : ∀ i∈s, Integrable (ℓ i) μ)
    (hnorm : ∀ i∈s, (∫ x, Real.exp (ℓ i x) ∂μ)=1)
    (K : ℝ) (hK : 0≤K) (hre : ∀ i∈s, 0≤(σ i).re)
    (him : ∀ i∈s, |(σ i).im|≤K*(σ i).re)
    (hcap : 2*∑ i∈s, (σ i).re≤1) :
    ‖partition μ (interpolationWeight s σ ℓ)-1+
      ∑ i∈s, σ i*(logIntegralDeficit μ (ℓ i):ℂ)‖+
      (∫ x, ‖interpolationWeight s σ ℓ x-1‖^2 ∂μ)≤
        (2*interpolationRemainderConstant K)*∑ i∈s, (σ i).re*logIntegralDeficit μ (ℓ i) := by
  have hL2 := memLp_interpolationWeight_sub_one_two s σ ℓ hmeas hnorm hre hcap
  have hA := integrable_of_memLp_sub_one hL2
  have hRem : Integrable
      (fun x => interpolationWeight s σ ℓ x-1-interpolationExponent s σ ℓ x) μ :=
    (hA.sub (integrable_const (1:ℂ))).sub (integrable_interpolationExponent s σ ℓ hℓ)
  have hSquare : Integrable (fun x => ‖interpolationWeight s σ ℓ x-1‖^2) μ :=
    hL2.integrable_norm_pow (by norm_num)
  have hRsum : Integrable (fun x => ∑ i∈s, (σ i).re*(Real.exp (ℓ i x)-1-ℓ i x)) μ :=
    integrable_finsetSum _ (fun i hi =>
      (integrable_log_exp_remainder (hℓ i hi) (hnorm i hi)).const_mul (σ i).re)
  have hBound := integral_mono (hRem.norm.add hSquare)
    (hRsum.const_mul (2*interpolationRemainderConstant K))
    (fun x => interpolation_remainders_weighted s σ (fun i => ℓ i x) K hK hre him hcap)
  simp only [Pi.add_apply] at hBound
  rw [integral_add hRem.norm hSquare,integral_const_mul,
    integral_weighted_log_exp_remainder s (fun i => (σ i).re) ℓ hℓ hnorm] at hBound
  rw [←integral_interpolation_remainder s σ ℓ hℓ hA]
  exact (add_le_add (norm_integral_le_integral_norm _) le_rfl).trans hBound

/-- Centering also retains the individual deficits, rather than their unweighted sum. -/
theorem norm_sum_mul_logIntegralDeficit_le_weighted (s : Finset ι) (σ : ι → ℂ)
    (ℓ : ι → Ω → ℝ) (hℓ : ∀ i∈s, Integrable (ℓ i) μ)
    (hnorm : ∀ i∈s, (∫ x, Real.exp (ℓ i x) ∂μ)=1)
    (K : ℝ) (hre : ∀ i∈s, 0≤(σ i).re)
    (him : ∀ i∈s, |(σ i).im|≤K*(σ i).re) :
    ‖∑ i∈s, σ i*(logIntegralDeficit μ (ℓ i):ℂ)‖≤
      (1+K)*∑ i∈s, (σ i).re*logIntegralDeficit μ (ℓ i) := by
  have he (i) (hi : i∈s) : |logIntegralDeficit μ (ℓ i)|=logIntegralDeficit μ (ℓ i) :=
    abs_of_nonneg (logIntegralDeficit_nonneg (hℓ i hi) (hnorm i hi))
  have h := norm_sum_mul_real_le s σ (fun i => logIntegralDeficit μ (ℓ i)) K hre him
  simpa only [Finset.sum_congr rfl (fun i hi => congrArg ((σ i).re*·) (he i hi))] using h

/-- Actual unnormalized partition proximity with no family-size inflation. -/
theorem norm_partition_interpolationWeight_sub_one_le_weighted (s : Finset ι) (σ : ι → ℂ)
    (ℓ : ι → Ω → ℝ) (hmeas : ∀ i∈s, Measurable (ℓ i))
    (hℓ : ∀ i∈s, Integrable (ℓ i) μ)
    (hnorm : ∀ i∈s, (∫ x, Real.exp (ℓ i x) ∂μ)=1)
    (K : ℝ) (hK : 0≤K) (hre : ∀ i∈s, 0≤(σ i).re)
    (him : ∀ i∈s, |(σ i).im|≤K*(σ i).re)
    (hcap : 2*∑ i∈s, (σ i).re≤1) :
    ‖partition μ (interpolationWeight s σ ℓ)-1‖≤
      (2*interpolationRemainderConstant K+1+K)*∑ i∈s, (σ i).re*logIntegralDeficit μ (ℓ i) := by
  have he := integral_interpolation_remainders_weighted s σ ℓ hmeas hℓ hnorm K hK hre him hcap
  have hl := norm_sum_mul_logIntegralDeficit_le_weighted s σ ℓ hℓ hnorm K hre him
  have hs : 0≤∫ x, ‖interpolationWeight s σ ℓ x-1‖^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have ht := norm_sub_le
    (partition μ (interpolationWeight s σ ℓ)-1+∑ i∈s, σ i*(logIntegralDeficit μ (ℓ i):ℂ))
    (∑ i∈s, σ i*(logIntegralDeficit μ (ℓ i):ℂ))
  simp only [add_sub_cancel_right] at ht
  nlinarith

variable (s : Finset ι) (νs : ι → Measure Ω) [∀ i, IsProbabilityMeasure (νs i)]

/-- This is the actual reverse KL, with finiteness required before conversion to reals. -/
theorem integral_interpolation_remainders_weighted_kl
    (hνμ : ∀ i∈s, νs i≪μ) (hfinite : ∀ i∈s, klDiv μ (νs i)≠∞)
    (σ : ι → ℂ) (K : ℝ) (hK : 0≤K) (hre : ∀ i∈s, 0≤(σ i).re)
    (him : ∀ i∈s, |(σ i).im|≤K*(σ i).re) (hcap : 2*∑ i∈s, (σ i).re≤1) :
    ‖partition μ (interpolationWeight s σ (fun i => llr (νs i) μ))-1+
      ∑ i∈s, σ i*((klDiv μ (νs i)).toReal:ℂ)‖+
      (∫ x, ‖interpolationWeight s σ (fun i => llr (νs i) μ) x-1‖^2 ∂μ)≤
      (2*interpolationRemainderConstant K)*∑ i∈s, (σ i).re*(klDiv μ (νs i)).toReal := by
  have he (i) (hi : i∈s) := logIntegralDeficit_reverse_llr_eq_klDiv_toReal (hfinite i hi)
  have h := integral_interpolation_remainders_weighted s σ (fun i => llr (νs i) μ)
    (fun i _ => measurable_llr _ _) (fun i hi => integrable_reverse_llr_of_klDiv_ne_top (hfinite i hi))
    (fun i hi => integral_exp_reverse_llr_eq_one (klDiv_ne_top_iff.mp (hfinite i hi)).1 (hνμ i hi))
    K hK hre him hcap
  simpa only [Finset.sum_congr rfl (fun i hi => congrArg (fun t : ℝ => σ i*(t:ℂ)) (he i hi)),
    Finset.sum_congr rfl (fun i hi => congrArg ((σ i).re*·) (he i hi))] using h

/-- The partition estimate uses the same weighted actual reverse-KL budget. -/
theorem norm_partition_interpolationWeight_sub_one_le_weighted_kl
    (hνμ : ∀ i∈s, νs i≪μ) (hfinite : ∀ i∈s, klDiv μ (νs i)≠∞)
    (σ : ι → ℂ) (K : ℝ) (hK : 0≤K) (hre : ∀ i∈s, 0≤(σ i).re)
    (him : ∀ i∈s, |(σ i).im|≤K*(σ i).re) (hcap : 2*∑ i∈s, (σ i).re≤1) :
    ‖partition μ (interpolationWeight s σ (fun i => llr (νs i) μ))-1‖≤
      (2*interpolationRemainderConstant K+1+K)*∑ i∈s, (σ i).re*(klDiv μ (νs i)).toReal := by
  have h := norm_partition_interpolationWeight_sub_one_le_weighted s σ (fun i => llr (νs i) μ)
    (fun i _ => measurable_llr _ _) (fun i hi => integrable_reverse_llr_of_klDiv_ne_top (hfinite i hi))
    (fun i hi => integral_exp_reverse_llr_eq_one (klDiv_ne_top_iff.mp (hfinite i hi)).1 (hνμ i hi))
    K hK hre him hcap
  have he := Finset.sum_congr rfl (fun i hi => congrArg ((σ i).re*·)
    (logIntegralDeficit_reverse_llr_eq_klDiv_toReal (hfinite i hi)))
  rwa [he] at h

end SqrtDiffusion.Posterior
