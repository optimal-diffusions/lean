import SqrtDiffusion.Posterior.TiltConditioningMeanSupport

/-! # Genuine Gaussian Lp comparison of full and restricted likelihood means -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior

/-- Holder with two genuinely bounded multipliers preserves the exact numerator
and denominator terms in a normalized-ratio error. -/
theorem normalized_ratio_error_memLp_bound {H E : Type*} [MeasurableSpace H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : Measure H} [IsFiniteMeasure ν]
    (p : ℝ≥0∞) (hp : 1 ≤ p) (A z : H → ℝ) (N M : H → E)
    (hA : AEStronglyMeasurable A ν) (hM : AEStronglyMeasurable M ν)
    (C R : ℝ) (hAbound : ∀ᵐ g ∂ν, ‖A g‖ ≤ C) (hMbound : ∀ᵐ g ∂ν, ‖M g‖ ≤ R)
    (hN : MemLp N p ν) (hz : MemLp z p ν) :
    MemLp (fun g => A g • (N g - z g • M g)) p ν ∧
    eLpNorm (fun g => A g • (N g - z g • M g)) p ν ≤
      ENNReal.ofReal C * (eLpNorm N p ν + ENNReal.ofReal R * eLpNorm z p ν) := by
  have hAinf : MemLp A ∞ ν := MemLp.of_bound hA C hAbound
  have hMinf : MemLp M ∞ ν := MemLp.of_bound hM R hMbound
  have hP : MemLp (fun g => z g • M g) p ν := hz.smul hMinf
  have hD : MemLp (fun g => N g - z g • M g) p ν := hN.sub hP
  have hAll : MemLp (fun g => A g • (N g - z g • M g)) p ν := hAinf.smul hD
  refine ⟨hAll, ?_⟩
  have hbA : eLpNorm A ∞ ν ≤ ENNReal.ofReal C := by
    simpa only [eLpNorm_exponent_top hA] using eLpNormEssSup_le_of_ae_bound hAbound
  have hbM : eLpNorm M ∞ ν ≤ ENNReal.ofReal R := by
    simpa only [eLpNorm_exponent_top hM] using eLpNormEssSup_le_of_ae_bound hMbound
  have hbP : eLpNorm (fun g => z g • M g) p ν ≤ ENNReal.ofReal R * eLpNorm z p ν := by
    apply (eLpNorm_smul_le_mul_eLpNorm (p := p) (q := ∞) hz.aestronglyMeasurable hM).trans
    simpa only [mul_comm] using mul_le_mul (le_rfl : eLpNorm z p ν ≤ eLpNorm z p ν) hbM (zero_le) (zero_le)
  calc
    _ ≤ eLpNorm A ∞ ν * eLpNorm (fun g => N g - z g • M g) p ν :=
      eLpNorm_smul_le_mul_eLpNorm (p := ∞) (q := p) hA hD.aestronglyMeasurable
    _ ≤ ENNReal.ofReal C * (eLpNorm N p ν + eLpNorm (fun g => z g • M g) p ν) := by
      exact mul_le_mul hbA (eLpNorm_sub_le hp) (zero_le) (zero_le)
    _ ≤ _ := mul_le_mul le_rfl (add_le_add le_rfl hbP) (zero_le) (zero_le)


variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The actual full-minus-restricted vector mean has a genuine Gaussian Lp
bound; the discarded denominator is included with its support factor R. -/
theorem gaussianTiltMean_sub_tiltConditioning_memLp_bound (t p c K R : ℝ)
    (hp : 2 ≤ p) (hc : 0 < c) (hR : 0 ≤ R) (hsmall : t ^ 2 * p ^ 2 ≤ c / 8)
    (β r : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hcenter : ∫ ω, U ω ∂μ = 0)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K)
    (hcut : K + Real.log 2 ≤ c * R ^ 2) :
    MemLp (fun g => gaussianTiltMean μ (t ^ 2) t β U g -
      gaussianTiltMean (tiltConditioningLaw μ r U R) (t ^ 2) t β U g)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => gaussianTiltMean μ (t ^ 2) t β U g -
      gaussianTiltMean (tiltConditioningLaw μ r U R) (t ^ 2) t β U g)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (Real.exp (t ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂μ) / 2) *
        (Real.sqrt (2 * p / c) + R) *
        Real.exp (K - c * R ^ 2 / 2 + 2 * t ^ 4 * p * ‖β‖ ^ 2 / c)) := by
  let ν := tiltConditioningLaw μ r U R
  let M := gaussianTiltMean ν (t ^ 2) t β U
  let A := fun g => (gaussianTiltPartition μ (t ^ 2) t β U g)⁻¹
  let N := fun g => ∫ ω in (tiltConditioningSet r U R)ᶜ, tiltConditioningLikelihoodWeight t β g (U ω) • U ω ∂μ
  let z := fun g => ∫ ω in (tiltConditioningSet r U R)ᶜ, tiltConditioningLikelihoodWeight t β g (U ω) ∂μ
  let C := Real.exp (t ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂μ) / 2)
  have hApos : μ (tiltConditioningSet r U R) ≠ 0 := by
    have h := real_measure_tiltConditioningSet_ge_half r U hU c K R hc hR hexp hK hcut
    intro heq
    simp only [Measure.real, heq, ENNReal.toReal_zero] at h
    norm_num at h
  have : IsProbabilityMeasure ν := isProbabilityMeasure_tiltConditioningLaw r U R hApos
  have hiU := integrable_tiltConditioning_signal r U hU c hc hexp
  have hi2 := integrable_tiltConditioning_norm_sq r U hU c hc hexp
  have hAm : AEStronglyMeasurable A (stdGaussian (EuclideanSpace ℝ ι)) := by
    exact (measurable_gaussianWeightedNumerator t U (fun ω => Real.exp (t ^ 2 * ⟪β, U ω⟫)) hU (by fun_prop)).inv.aestronglyMeasurable
  have hMm : AEStronglyMeasurable M (stdGaussian (EuclideanSpace ℝ ι)) :=
    (measurable_gaussianTiltMean (t ^ 2) t β U hU).aestronglyMeasurable
  have hAb : ∀ᵐ g ∂stdGaussian (EuclideanSpace ℝ ι), ‖A g‖ ≤ C := Filter.Eventually.of_forall fun g => by
    have h := gaussianTiltPartition_unbounded_anchor_inv_le t β g U hU hiU hi2 hcenter
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  have hMb : ∀ᵐ g ∂stdGaussian (EuclideanSpace ℝ ι), ‖M g‖ ≤ R :=
    Filter.Eventually.of_forall fun g => (gaussianTiltMean_tiltConditioning_support t β g r U hU R hR hApos).1
  have hN := tiltConditioning_vector_tail_memLp_bound t p c K R hp hc hR hsmall β r U hU hexp hK
  have hz := tiltConditioning_partition_tail_memLp_bound t p c K R hp hc hR hsmall β r U hU hexp hK
  have h := normalized_ratio_error_memLp_bound (ENNReal.ofReal p) (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith))
    A z N M hAm hMm C R hAb hMb hN.1 hz.1
  have heq : (fun g => A g • (N g - z g • M g)) =
      (fun g => gaussianTiltMean μ (t ^ 2) t β U g - gaussianTiltMean ν (t ^ 2) t β U g) := by
    funext g
    exact (gaussianTiltMean_sub_tiltConditioning_eq t β g r U hU hiU hi2 hcenter R hR hApos).symm
  rw [heq] at h
  refine ⟨h.1, h.2.trans ?_⟩
  have hb := add_le_add hN.2 (mul_le_mul (le_rfl : ENNReal.ofReal R ≤ ENNReal.ofReal R) hz.2 (zero_le) (zero_le))
  apply (mul_le_mul (le_rfl : ENNReal.ofReal C ≤ ENNReal.ofReal C) hb (zero_le) (zero_le)).trans_eq
  rw [← ENNReal.ofReal_mul hR, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 1
  ring

/-- The actual full-minus-restricted residual projection has a genuine Gaussian Lp
bound; the discarded denominator is included with its support factor R², without a residual norm. -/
theorem inner_gaussianTiltMean_sub_tiltConditioning_memLp_bound (t p c K R : ℝ)
    (hp : 2 ≤ p) (hc : 0 < c) (hR : 0 ≤ R) (hsmall : t ^ 2 * p ^ 2 ≤ c / 8)
    (β r : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hcenter : ∫ ω, U ω ∂μ = 0)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K)
    (hcut : K + Real.log 2 ≤ c * R ^ 2) :
    MemLp (fun g => ⟪r, gaussianTiltMean μ (t ^ 2) t β U g -
      gaussianTiltMean (tiltConditioningLaw μ r U R) (t ^ 2) t β U g⟫)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => ⟪r, gaussianTiltMean μ (t ^ 2) t β U g -
      gaussianTiltMean (tiltConditioningLaw μ r U R) (t ^ 2) t β U g⟫)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (Real.exp (t ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂μ) / 2) *
        (4 * p / c + R ^ 2) *
        Real.exp (K - c * R ^ 2 / 2 + 2 * t ^ 4 * p * ‖β‖ ^ 2 / c)) := by
  let ν := tiltConditioningLaw μ r U R
  let M := fun g => ⟪r, gaussianTiltMean ν (t ^ 2) t β U g⟫
  let A := fun g => (gaussianTiltPartition μ (t ^ 2) t β U g)⁻¹
  let N := fun g => ∫ ω in (tiltConditioningSet r U R)ᶜ, tiltConditioningLikelihoodWeight t β g (U ω) * ⟪r, U ω⟫ ∂μ
  let z := fun g => ∫ ω in (tiltConditioningSet r U R)ᶜ, tiltConditioningLikelihoodWeight t β g (U ω) ∂μ
  let C := Real.exp (t ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂μ) / 2)
  have hApos : μ (tiltConditioningSet r U R) ≠ 0 := by
    have h := real_measure_tiltConditioningSet_ge_half r U hU c K R hc hR hexp hK hcut
    intro heq
    simp only [Measure.real, heq, ENNReal.toReal_zero] at h
    norm_num at h
  have : IsProbabilityMeasure ν := isProbabilityMeasure_tiltConditioningLaw r U R hApos
  have hiU := integrable_tiltConditioning_signal r U hU c hc hexp
  have hi2 := integrable_tiltConditioning_norm_sq r U hU c hc hexp
  have hAm : AEStronglyMeasurable A (stdGaussian (EuclideanSpace ℝ ι)) := by
    exact (measurable_gaussianWeightedNumerator t U (fun ω => Real.exp (t ^ 2 * ⟪β, U ω⟫)) hU (by fun_prop)).inv.aestronglyMeasurable
  have hMm : AEStronglyMeasurable M (stdGaussian (EuclideanSpace ℝ ι)) :=
    (by have hm := measurable_gaussianTiltMean (μ := ν) (t ^ 2) t β U hU; apply Measurable.aestronglyMeasurable; dsimp [M]; fun_prop)
  have hAb : ∀ᵐ g ∂stdGaussian (EuclideanSpace ℝ ι), ‖A g‖ ≤ C := Filter.Eventually.of_forall fun g => by
    have h := gaussianTiltPartition_unbounded_anchor_inv_le t β g U hU hiU hi2 hcenter
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  have hMb : ∀ᵐ g ∂stdGaussian (EuclideanSpace ℝ ι), ‖M g‖ ≤ R ^ 2 :=
    Filter.Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs]
      exact (gaussianTiltMean_tiltConditioning_support t β g r U hU R hR hApos).2
  have hN := tiltConditioning_residual_tail_memLp_bound t p c K R hp hc hR hsmall β r U hU hexp hK
  have hz := tiltConditioning_partition_tail_memLp_bound t p c K R hp hc hR hsmall β r U hU hexp hK
  have h := normalized_ratio_error_memLp_bound (ENNReal.ofReal p) (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith))
    A z N M hAm hMm C (R ^ 2) hAb hMb hN.1 hz.1
  have heq : (fun g => A g • (N g - z g • M g)) =
      (fun g => ⟪r, gaussianTiltMean μ (t ^ 2) t β U g - gaussianTiltMean ν (t ^ 2) t β U g⟫) := by
    funext g
    symm
    rw [gaussianTiltMean_sub_tiltConditioning_eq t β g r U hU hiU hi2 hcenter R hR hApos,
      inner_smul_right, inner_sub_right, inner_smul_right,
      ← integral_inner ((integrable_tiltConditioningLikelihood_signal_section t β g U hU hiU).integrableOn (s := (tiltConditioningSet r U R)ᶜ)) r]
    simp only [inner_smul_right, smul_eq_mul]
    rfl
  rw [heq] at h
  refine ⟨h.1, h.2.trans ?_⟩
  have hb := add_le_add hN.2 (mul_le_mul (le_rfl : ENNReal.ofReal (R ^ 2) ≤ ENNReal.ofReal (R ^ 2)) hz.2 (zero_le) (zero_le))
  apply (mul_le_mul (le_rfl : ENNReal.ofReal C ≤ ENNReal.ofReal C) hb (zero_le) (zero_le)).trans_eq
  rw [← ENNReal.ofReal_mul (sq_nonneg R), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 1
  ring

end SqrtDiffusion.Posterior
