import SqrtDiffusion.Posterior.GaussianUnboundedReplica
import SqrtDiffusion.Posterior.GaussianAnchoredLinearization

/-! # Genuine unbounded Gaussian likelihood mean normalization -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Every fixed Gaussian exponential section is integrable for an arbitrary
measurable signal law, by completing the square. -/
theorem integrable_unbounded_gaussianExponential_section (t : ℝ) (g : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) :
    Integrable (fun ω => gaussianExponential t g (U ω)) μ := by
  refine (integrable_const (Real.exp (‖g‖ ^ 2 / 2))).mono'
    (by unfold gaussianExponential; fun_prop) ?_
  exact Filter.Eventually.of_forall fun ω => norm_gaussianExponential_le_exp_norm_sq t g (U ω)

/-- Actual Jensen normalization for an unbounded centered signal. -/
theorem gaussianTiltPartition_unbounded_lower (t : ℝ) (U : Ω → EuclideanSpace ℝ ι)
    (hU : Measurable U) (hiU : Integrable U μ) (hi2 : Integrable (fun ω => ‖U ω‖ ^ 2) μ)
    (hcenter : ∫ ω, U ω ∂μ = 0) (g : EuclideanSpace ℝ ι) :
    Real.exp (-t ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂μ) / 2) ≤ gaussianTiltPartition μ 0 t 0 U g := by
  let φ := fun ω => t * ⟪g, U ω⟫ - t ^ 2 * ‖U ω‖ ^ 2 / 2
  have hiφ : Integrable φ μ := ((hiU.const_inner g).const_mul t).sub
    ((hi2.const_mul (t ^ 2)).div_const 2)
  have heq (ω : Ω) : Real.exp (φ ω) = gaussianExponential t g (U ω) := by
    unfold gaussianExponential
    dsimp [φ]
    rw [real_inner_comm g (U ω)]
  have hexp : Integrable (fun ω => Real.exp (φ ω)) μ := by
    simpa only [heq] using integrable_unbounded_gaussianExponential_section t g U hU
  have hmean : (∫ ω, φ ω ∂μ) = -t ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂μ) / 2 := by
    dsimp [φ]
    rw [integral_sub (f := fun ω => t * ⟪g, U ω⟫) (g := fun ω => t ^ 2 * ‖U ω‖ ^ 2 / 2)
      ((hiU.const_inner g).const_mul t) ((hi2.const_mul (t ^ 2)).div_const 2),
      integral_const_mul, integral_div, integral_const_mul, integral_inner hiU g, hcenter, inner_zero_right]
    ring
  have h := exp_integral_le_integral_exp_real φ hiφ hexp
  rw [hmean] at h
  simpa only [gaussianTiltPartition, gaussianWeightedNumerator, zero_mul, Real.exp_zero, one_mul, heq] using h

/-- The exponential moment bounds the actual radial second moment by Jensen. -/
theorem integral_norm_sq_le_of_exponential (c₁ K : ℝ) (hc : 0 < c₁)
    (U : Ω → EuclideanSpace ℝ ι) (hi2 : Integrable (fun ω => ‖U ω‖ ^ 2) μ)
    (hexp : Integrable (fun ω => Real.exp (c₁ * ‖U ω‖ ^ 2)) μ)
    (hK : ∫ ω, Real.exp (c₁ * ‖U ω‖ ^ 2) ∂μ ≤ Real.exp K) :
    ∫ ω, ‖U ω‖ ^ 2 ∂μ ≤ K / c₁ := by
  have h := exp_integral_le_integral_exp_real (fun ω => c₁ * ‖U ω‖ ^ 2) (hi2.const_mul c₁) hexp
  rw [integral_const_mul] at h
  have hs := Real.exp_le_exp.mp (h.trans hK)
  exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hs)

/-- A moment-based Jensen denominator costs at most two; no bounded support
is introduced in this normalization step. -/
theorem gaussianVectorLikelihoodMean_unbounded_memLp_bound (t : ℝ) (p : ℝ≥0∞)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (hiU : Integrable U μ)
    (hi2 : Integrable (fun ω => ‖U ω‖ ^ 2) μ) (hcenter : ∫ ω, U ω ∂μ = 0)
    (hsmall : t ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂μ) ≤ 1)
    (hN : MemLp (gaussianVectorNumerator μ t U) p (stdGaussian (EuclideanSpace ℝ ι))) :
    MemLp (gaussianVectorLikelihoodMean μ t U) p (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (gaussianVectorLikelihoodMean μ t U) p (stdGaussian (EuclideanSpace ℝ ι)) ≤
        2 * eLpNorm (gaussianVectorNumerator μ t U) p (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hm : AEStronglyMeasurable (gaussianVectorLikelihoodMean μ t U) (stdGaussian (EuclideanSpace ℝ ι)) :=
    (measurable_gaussianVectorLikelihoodMean t U hU).aestronglyMeasurable
  have hpoint : ∀ᵐ g ∂stdGaussian (EuclideanSpace ℝ ι),
      ‖gaussianVectorLikelihoodMean μ t U g‖ ≤ 2 * ‖gaussianVectorNumerator μ t U g‖ := by
    filter_upwards [] with g
    have hpart := gaussianTiltPartition_unbounded_lower t U hU hiU hi2 hcenter g
    have he : Real.exp (t ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂μ) / 2) ≤ 2 :=
      exp_le_two_of_le_half _ (by linarith)
    have hlow : (1 / 2 : ℝ) ≤ gaussianTiltPartition μ 0 t 0 U g := by
      have hl : (1 / 2 : ℝ) ≤ Real.exp (-t ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂μ) / 2) := by
        rw [show -t ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂μ) / 2 = -(t ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂μ) / 2) by ring,
          Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)]
        linarith
      exact hl.trans hpart
    have hpos : 0 < gaussianTiltPartition μ 0 t 0 U g := by linarith
    have hinv : |(gaussianTiltPartition μ 0 t 0 U g)⁻¹| ≤ 2 := by
      rw [abs_inv, abs_of_pos hpos, inv_le_iff_one_le_mul₀ hpos]
      linarith
    unfold gaussianVectorLikelihoodMean
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
  refine ⟨(hN.const_smul (2 : ℝ)).mono hm ?_, ?_⟩
  · simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using hpoint
  · simpa only [ENNReal.ofReal_ofNat] using eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm hpoint p

/-- All finiteness and normalization premises follow from the actual
exponential moment; both covariance and tail retain the amplitude factor. -/
theorem gaussianVectorLikelihoodMean_unbounded_hypercontractive (t ρ p c₁ K R : ℝ) (hp : 2 ≤ p)
    (hρ : |ρ| ≤ 1) (hρp : (p - 1) * ρ ^ 2 ≤ 1) (hc : 0 < c₁)
    (ht : t ^ 2 ≤ c₁ / 2) (hR : 0 ≤ R) (hsmall : t ^ 2 * R ^ 2 ≤ 1)
    (hcut : 8 * K / c₁ ≤ R ^ 2)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (hcenter : ∫ ω, U ω ∂μ = 0)
    (hexp : Integrable (fun ω => Real.exp (c₁ * ‖U ω‖ ^ 2)) μ)
    (hK : ∫ ω, Real.exp (c₁ * ‖U ω‖ ^ 2) ∂μ ≤ Real.exp K) :
    MemLp (gaussianVectorLikelihoodMean μ (t * ρ) U) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (gaussianVectorLikelihoodMean μ (t * ρ) U) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      2 * ENNReal.ofReal (|t| * (2 * Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) +
        (4 / c₁) * Real.exp (-c₁ * R ^ 2 / 8))) := by
  have hi2 : Integrable (fun ω => ‖U ω‖ ^ 2) μ := by
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div, Real.exp_zero, one_mul] using
      integrable_gaussianWeighted_norm_sq 0 c₁ hc (by linarith) U hU hexp
  have hmU : MemLp U 2 μ := (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).2 hi2
  have hiU := hmU.integrable (by norm_num)
  have hmoment := integral_norm_sq_le_of_exponential c₁ K hc U hi2 hexp hK
  have hM0 : 0 ≤ ∫ ω, ‖U ω‖ ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have hKR : K / c₁ ≤ R ^ 2 := by
    have hcut' : 8 * (K / c₁) ≤ R ^ 2 := by convert hcut using 1; ring
    have hK0 : 0 ≤ K / c₁ := hM0.trans hmoment
    nlinarith
  have hMR := hmoment.trans hKR
  have hρsq : ρ ^ 2 ≤ 1 := by nlinarith [sq_abs ρ, mul_self_le_mul_self (abs_nonneg ρ) hρ]
  have hs : (t * ρ) ^ 2 ≤ t ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hρsq (sq_nonneg t)]
  have hMsmall : (t * ρ) ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂μ) ≤ 1 :=
    (mul_le_mul hs hMR hM0 (sq_nonneg t)).trans hsmall
  have hN := gaussianVectorNumerator_unbounded_memLp_bound t ρ p c₁ K R hp hρ hρp hc ht hR
    hsmall hcut U hU hcenter hexp hK
  have h := gaussianVectorLikelihoodMean_unbounded_memLp_bound (t * ρ) (ENNReal.ofReal p) U
    hU hiU hi2 hcenter hMsmall hN.1
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left hN.2 (by positivity))⟩

/-- Actual anchored unbounded likelihood means: translation preserves the
amplitude factor on both the covariance and exponentially small tail. -/
theorem gaussianTiltMean_unbounded_hypercontractive (t ρ p c₁ K R : ℝ) (hp : 2 ≤ p)
    (hρ : |ρ| ≤ 1) (hρp : (2 * p - 1) * ρ ^ 2 ≤ 1) (hc : 0 < c₁)
    (ht : t ^ 2 ≤ c₁ / 2) (hR : 0 ≤ R) (hsmall : t ^ 2 * R ^ 2 ≤ 1)
    (hcut : 8 * K / c₁ ≤ R ^ 2)
    (β : EuclideanSpace ℝ ι) (hβ : ‖β‖ ≤ R)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (hcenter : ∫ ω, U ω ∂μ = 0)
    (hexp : Integrable (fun ω => Real.exp (c₁ * ‖U ω‖ ^ 2)) μ)
    (hK : ∫ ω, Real.exp (c₁ * ‖U ω‖ ^ 2) ∂μ ≤ Real.exp K) :
    MemLp (gaussianTiltMean μ ((t * ρ) ^ 2) (t * ρ) β U) (ENNReal.ofReal p)
        (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (gaussianTiltMean μ ((t * ρ) ^ 2) (t * ρ) β U) (ENNReal.ofReal p)
        (stdGaussian (EuclideanSpace ℝ ι)) ≤
      4 * ENNReal.ofReal (|t| * (2 * Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) +
        (4 / c₁) * Real.exp (-c₁ * R ^ 2 / 8))) := by
  let s := t * ρ
  have hbase := gaussianVectorLikelihoodMean_unbounded_hypercontractive t ρ (2 * p) c₁ K R (by linarith)
    hρ hρp hc ht hR hsmall hcut U hU hcenter hexp hK
  have hshift := gaussianTranslation_memLp_bound (s • β) p (by linarith) hbase.1
  have heq : gaussianTiltMean μ (s ^ 2) s β U = fun g => gaussianVectorLikelihoodMean μ s U (s • β + g) := by
    funext g
    exact gaussianTiltMean_eq_translated_likelihoodMean s β U g
  have hρsq : ρ ^ 2 ≤ 1 := by nlinarith [sq_abs ρ, mul_self_le_mul_self (abs_nonneg ρ) hρ]
  have hnorm : ‖s • β‖ ^ 2 ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hb : ‖β‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hβ 2
    have hs : s ^ 2 ≤ t ^ 2 := by dsimp [s]; nlinarith [mul_le_mul_of_nonneg_left hρsq (sq_nonneg t)]
    exact (mul_le_mul hs hb (sq_nonneg _) (sq_nonneg _)).trans hsmall
  have hexpShift : Real.exp (‖s • β‖ ^ 2 / (2 * p)) ≤ 2 := by
    apply exp_le_two_of_le_half
    rw [div_le_iff₀ (by linarith : 0 < 2 * p)]
    nlinarith
  rw [heq]
  refine ⟨hshift.1, hshift.2.trans ?_⟩
  calc
    _ ≤ ENNReal.ofReal 2 * (2 * ENNReal.ofReal (|t| *
        (2 * Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) +
          (4 / c₁) * Real.exp (-c₁ * R ^ 2 / 8)))) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal hexpShift) hbase.2
    _ = _ := by norm_num only [ENNReal.ofReal_ofNat]; ring

end SqrtDiffusion.Posterior
