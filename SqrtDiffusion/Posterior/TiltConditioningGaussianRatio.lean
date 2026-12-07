import SqrtDiffusion.Posterior.TiltConditioningBoundedProjection
import SqrtDiffusion.Posterior.TiltConditioningGaussianProjectionTail

/-! # Actual full/restricted Gaussian projection ratio, including denominator tails -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- The real-order polynomial factor is exactly the dimension-free 2p/sqrt(c). -/
theorem tiltConditioning_gaussianProjection_tail_factor (p c : ℝ) (hp : 0 < p) (hc : 0 < c) :
    Real.sqrt (2 * p) * momentFactor (p / 2) (c / 4) ^ (1 / p) = 2 * p / Real.sqrt c := by
  rw [show p / 2 = (1 / 2 : ℝ) * p by ring,
    tiltConditioning_momentFactor_root p (1 / 2) c hp (by norm_num) hc,
    show 4 * (1 / 2 : ℝ) * p / c = 2 * p / c by ring, ← Real.sqrt_eq_rpow,
    Real.sqrt_div (by positivity) c, ← mul_div_assoc, Real.mul_self_sqrt (by positivity)]

/-- Explicit bound on the full Gaussian projection of the actual restricted mean. -/
def tiltConditioningProjectionMeanBound (μ : Measure Ω) (t p : ℝ)
    (β r : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (R : ℝ) : ℝ :=
  Real.sqrt (2 * p) * ‖tiltConditioningMean μ r U R‖ +
    2 * R * Real.sqrt (2 * p) * Real.exp (4 * t ^ 2 * p * R ^ 2 +
      2 * t ^ 2 * R * ‖β - tiltConditioningMean μ r U R‖)

/-- The actual scalar Gaussian projection error keeps both numerator and
restricted-mean times denominator-tail terms. -/
theorem gaussianProjection_gaussianTiltMean_sub_tiltConditioning_memLp_bound
    (t p c K R : ℝ) (hp : 2 ≤ p) (hc : 0 < c) (hR : 0 ≤ R)
    (hsmall : t ^ 2 * p ^ 2 ≤ c / 32)
    (β r : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hcenter : ∫ ω, U ω ∂μ = 0)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K)
    (hcut : K + Real.log 2 ≤ c * R ^ 2) :
    MemLp (fun g => ⟪g, gaussianTiltMean μ (t ^ 2) t β U g -
      gaussianTiltMean (tiltConditioningLaw μ r U R) (t ^ 2) t β U g⟫)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => ⟪g, gaussianTiltMean μ (t ^ 2) t β U g -
      gaussianTiltMean (tiltConditioningLaw μ r U R) (t ^ 2) t β U g⟫)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (Real.exp (t ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂μ) / 2) *
        ((2 * p / Real.sqrt c) *
          Real.exp (K - c * R ^ 2 / 2 + 2 * t ^ 4 * p * ‖β‖ ^ 2 / c) +
          tiltConditioningProjectionMeanBound μ t (2 * p) β r U R *
            Real.exp (K - c * R ^ 2 / 2 + 2 * t ^ 4 * (2 * p) * ‖β‖ ^ 2 / c))) := by
  let ν := tiltConditioningLaw μ r U R
  let M := fun g => ⟪g, gaussianTiltMean ν (t ^ 2) t β U g⟫
  let A := fun g => (gaussianTiltPartition μ (t ^ 2) t β U g)⁻¹
  let N := fun g => ∫ ω in (tiltConditioningSet r U R)ᶜ, ⟪g, U ω⟫ * tiltConditioningLikelihoodWeight t β g (U ω) ∂μ
  let z := fun g => ∫ ω in (tiltConditioningSet r U R)ᶜ, tiltConditioningLikelihoodWeight t β g (U ω) ∂μ
  let C := Real.exp (t ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂μ) / 2)
  have hp0 : 0 < p := by linarith
  have hApos : μ (tiltConditioningSet r U R) ≠ 0 := by
    have h := real_measure_tiltConditioningSet_ge_half r U hU c K R hc hR hexp hK hcut
    intro heq
    simp only [Measure.real, heq, ENNReal.toReal_zero] at h
    norm_num at h
  have : IsProbabilityMeasure ν := isProbabilityMeasure_tiltConditioningLaw r U R hApos
  have hiU := integrable_tiltConditioning_signal r U hU c hc hexp
  have hi2 := integrable_tiltConditioning_norm_sq r U hU c hc hexp
  have hmA : AEStronglyMeasurable A (stdGaussian (EuclideanSpace ℝ ι)) :=
    (measurable_gaussianWeightedNumerator t U (fun ω => Real.exp (t ^ 2 * ⟪β, U ω⟫)) hU (by fun_prop)).inv.aestronglyMeasurable
  have hbA : ∀ᵐ g ∂stdGaussian (EuclideanSpace ℝ ι), ‖A g‖ ≤ C := Filter.Eventually.of_forall fun g => by
    have h := gaussianTiltPartition_unbounded_anchor_inv_le t β g U hU hiU hi2 hcenter
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  have hAinf : MemLp A ∞ (stdGaussian (EuclideanSpace ℝ ι)) := MemLp.of_bound hmA C hbA
  have hAlp : eLpNorm A ∞ (stdGaussian (EuclideanSpace ℝ ι)) ≤ ENNReal.ofReal C := by
    simpa only [eLpNorm_exponent_top hmA] using eLpNormEssSup_le_of_ae_bound hbA
  have hN := tiltConditioning_gaussianProjection_tail_memLp_bound t p c K R hp hc hR (by linarith) β r U hU hexp hK
  rw [tiltConditioning_gaussianProjection_tail_factor p c hp0 hc] at hN
  have hz := tiltConditioning_partition_tail_memLp_bound t (2 * p) c K R (by linarith) hc hR (by nlinarith) β r U hU hexp hK
  have hM := gaussianProjection_tiltConditioningMean_memLp_bound t (2 * p) (by linarith) β r U hU R hR hApos
  have : (ENNReal.ofReal (2 * p)).HolderTriple (ENNReal.ofReal (2 * p)) (ENNReal.ofReal p) := by
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 2 * p),
      ← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have hP : MemLp (fun g => z g * M g) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) := hz.1.mul hM.1
  have hD : MemLp (fun g => N g - z g * M g) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) := hN.1.sub hP
  have hAll : MemLp (fun g => A g * (N g - z g * M g)) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) := hAinf.mul hD
  have heq : (fun g => A g * (N g - z g * M g)) =
      (fun g => ⟪g, gaussianTiltMean μ (t ^ 2) t β U g - gaussianTiltMean ν (t ^ 2) t β U g⟫) := by
    funext g
    symm
    rw [gaussianTiltMean_sub_tiltConditioning_eq t β g r U hU hiU hi2 hcenter R hR hApos,
      inner_smul_right, inner_sub_right, inner_smul_right,
      ← integral_inner ((integrable_tiltConditioningLikelihood_signal_section t β g U hU hiU).integrableOn (s := (tiltConditioningSet r U R)ᶜ)) g]
    simp only [inner_smul_right]
    dsimp [A, N, z, M]
    congr 2
    apply integral_congr_ae
    filter_upwards [] with ω
    ring
  refine ⟨heq ▸ hAll, ?_⟩
  rw [← heq]
  have hbP := eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal (2 * p)) (q := ENNReal.ofReal (2 * p))
    (r := ENNReal.ofReal p) hz.1.aestronglyMeasurable hM.1.aestronglyMeasurable
  simp only [smul_eq_mul] at hbP
  have hbD := eLpNorm_sub_le (μ := stdGaussian (EuclideanSpace ℝ ι)) (f := N) (g := fun g => z g * M g)
    (p := ENNReal.ofReal p) (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith))
  have hb := eLpNorm_smul_le_mul_eLpNorm (p := ∞) (q := ENNReal.ofReal p) (r := ENNReal.ofReal p) hmA hD.aestronglyMeasurable
  simp only [smul_eq_mul] at hb
  apply hb.trans
  apply (mul_le_mul hAlp (hbD.trans (add_le_add hN.2 (hbP.trans (mul_le_mul hz.2 hM.2 (zero_le) (zero_le))))) (zero_le) (zero_le)).trans_eq
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 1
  unfold tiltConditioningProjectionMeanBound
  ring

end SqrtDiffusion.Posterior
