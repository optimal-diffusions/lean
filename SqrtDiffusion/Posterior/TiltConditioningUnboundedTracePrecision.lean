import SqrtDiffusion.Posterior.TiltConditioningUnboundedPrecision
import SqrtDiffusion.Posterior.TiltConditioningGaussianRatio
import SqrtDiffusion.Posterior.TiltConditioningRawEnvelope

/-! # Actual unbounded odd-trace precision with normalized Gaussian projection errors -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The actual Gaussian projection comparison at precision a retains the bounded restricted mean. -/
theorem gaussianTiltMean_conditioning_projection_difference_precision
    (a p c K R : ℝ) (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hK1 : 1 ≤ K) (hR : 0 ≤ R)
    (β r : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K)
    (hE : Real.exp (K - c * R ^ 2 / 2) ≤ 1 / 2) (hcenter : ∫ ω, U ω ∂μ = 0)
    (hgauss : a * p ^ 2 ≤ c / 32) :
    MemLp (fun g => ⟪g, gaussianTiltMean μ a (Real.sqrt a) β U g -
      gaussianTiltMean (tiltConditioningLaw μ r U R) a (Real.sqrt a) β U g⟫)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (fun g => ⟪g, gaussianTiltMean μ a (Real.sqrt a) β U g -
        gaussianTiltMean (tiltConditioningLaw μ r U R) a (Real.sqrt a) β U g⟫)
        (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
        ENNReal.ofReal (Real.exp (2 * a * K / c) *
          ((2 * p / Real.sqrt c) * Real.exp (K - c * R ^ 2 / 2 + 2 * a ^ 2 * p * ‖β‖ ^ 2 / c) +
            tiltConditioningProjectionMeanBound μ (Real.sqrt a) (2 * p) β r U R *
              Real.exp (K - c * R ^ 2 / 2 + 2 * a ^ 2 * (2 * p) * ‖β‖ ^ 2 / c))) := by
  have hcut := tiltConditioning_cutoff_of_exp_le_half c K R hE
  have hcut' : K + Real.log 2 ≤ c * R ^ 2 := by
    nlinarith [mul_nonneg hc.le (sq_nonneg R)]
  have ht4 : (Real.sqrt a) ^ 4 = a ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt ha.le]
  have h := gaussianProjection_gaussianTiltMean_sub_tiltConditioning_memLp_bound
    (Real.sqrt a) p c K R hp hc hR (by rwa [Real.sq_sqrt ha.le]) β r U hU hcenter hexp hK hcut'
  simp only [Real.sq_sqrt ha.le, ht4] at h
  have hI := integral_tiltConditioning_norm_sq_le r U hU c K hc hK1 hexp hK
  have hJ : Real.exp (a * (∫ ω, ‖U ω‖ ^ 2 ∂μ) / 2) ≤ Real.exp (2 * a * K / c) := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ a * (4 * K / c) / 2 := by gcongr
      _ = _ := by ring
  refine ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hPnonneg : 0 ≤ tiltConditioningProjectionMeanBound μ (Real.sqrt a) (2 * p) β r U R := by
    unfold tiltConditioningProjectionMeanBound
    positivity
  gcongr

/-- The actual full odd trace adds the complete projection error divided by sqrt(a). -/
theorem gaussianTiltMean_unbounded_odd_trace_precision
    (a p c K R L : ℝ) (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hK1 : 1 ≤ K)
    (hR : 0 ≤ R) (hL1 : 1 ≤ L) (hLR : L ≤ R ^ 2)
    (β r : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (hβ : ‖β‖ ^ 2 ≤ L)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K)
    (hE : Real.exp (K - c * R ^ 2 / 2) ≤ 1 / 2)
    (herror : (14 * K / c) * Real.exp (K - c * R ^ 2 / 2) ≤ L)
    (hcenter : ∫ ω, U ω ∂μ = 0)
    (hcov : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ L)
    (hsmall : a * p * R ^ 2 ≤ 1 / 16) (hgauss : a * p ^ 2 ≤ c / 32) :
    MemLp (fun g => ⟪g, gaussianOddPart (gaussianTiltMean μ a (Real.sqrt a) β U) g⟫ / Real.sqrt a -
      ∑ i, secondMomentMatrix (μ := μ) U i i) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (fun g => ⟪g, gaussianOddPart (gaussianTiltMean μ a (Real.sqrt a) β U) g⟫ / Real.sqrt a -
        ∑ i, secondMomentMatrix (μ := μ) U i i) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
        ENNReal.ofReal (256 * p * L + (14 * K / c) * Real.exp (K - c * R ^ 2 / 2) +
          (Real.exp (2 * a * K / c) *
            ((2 * p / Real.sqrt c) * Real.exp (K - c * R ^ 2 / 2 + 2 * a ^ 2 * p * ‖β‖ ^ 2 / c) +
              tiltConditioningProjectionMeanBound μ (Real.sqrt a) (2 * p) β r U R *
                Real.exp (K - c * R ^ 2 / 2 + 2 * a ^ 2 * (2 * p) * ‖β‖ ^ 2 / c))) / Real.sqrt a) := by
  let M := gaussianTiltMean μ a (Real.sqrt a) β U
  let MA := gaussianTiltMean (tiltConditioningLaw μ r U R) a (Real.sqrt a) β U
  let F := fun g => ⟪g, M g - MA g⟫
  let D := fun g => F g / Real.sqrt a
  have hr := tiltConditioning_odd_trace_precision a p c K R L ha hp hc hK1 hR hL1 hLR
    β r U hU hβ hexp hK hE herror hcenter hcov hsmall
  have hd := gaussianTiltMean_conditioning_projection_difference_precision a p c K R ha hp hc hK1 hR
    β r U hU hexp hK hE hcenter hgauss
  have hD : MemLp D (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) := by
    simpa only [D, div_eq_mul_inv, mul_comm] using hd.1.const_mul (Real.sqrt a)⁻¹
  have hDb : eLpNorm D (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal ((Real.exp (2 * a * K / c) *
        ((2 * p / Real.sqrt c) * Real.exp (K - c * R ^ 2 / 2 + 2 * a ^ 2 * p * ‖β‖ ^ 2 / c) +
          tiltConditioningProjectionMeanBound μ (Real.sqrt a) (2 * p) β r U R *
            Real.exp (K - c * R ^ 2 / 2 + 2 * a ^ 2 * (2 * p) * ‖β‖ ^ 2 / c))) / Real.sqrt a) := by
    have heq : D = (Real.sqrt a)⁻¹ • F := by funext g; dsimp [D]; simp [div_eq_mul_inv, mul_comm]
    rw [heq, eLpNorm_const_smul, Real.enorm_eq_ofReal (by positivity)]
    apply (mul_le_mul le_rfl hd.2 (zero_le) (zero_le)).trans_eq
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have heq : (fun g => ⟪g, gaussianOddPart M g⟫ / Real.sqrt a - ∑ i, secondMomentMatrix (μ := μ) U i i) =
      fun g => (⟪g, gaussianOddPart MA g⟫ / Real.sqrt a - ∑ i, secondMomentMatrix (μ := μ) U i i) +
        gaussianEvenPart D g := by
    funext g
    dsimp [D, F]
    simp only [gaussianEvenPart, gaussianOddPart, inner_neg_left, inner_smul_right,
      inner_sub_right, smul_eq_mul]
    ring
  change MemLp (fun g => ⟪g, gaussianOddPart M g⟫ / Real.sqrt a - _) _ _ ∧
    eLpNorm (fun g => ⟪g, gaussianOddPart M g⟫ / Real.sqrt a - _) _ _ ≤ _
  rw [heq]
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith)
  refine ⟨hr.1.add (memLp_gaussianEvenPart D _ hD), ?_⟩
  apply (eLpNorm_add_le hp1).trans
  apply (add_le_add hr.2 ((eLpNorm_gaussianEvenPart_le D _ hp1 hD.aestronglyMeasurable).trans hDb)).trans_eq
  rw [← ENNReal.ofReal_add (by positivity) (by unfold tiltConditioningProjectionMeanBound; positivity)]

/-- The actual restricted mean's doubled-order projection factor has a uniform support envelope. -/
theorem tiltConditioningProjectionMeanBound_double_le (a p R : ℝ) (ha : 0 < a) (hp : 2 ≤ p)
    (hR : 1 ≤ R) (β r : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hβ : ‖β‖ ≤ R) (hA : μ (tiltConditioningSet r U R) ≠ 0)
    (hprec : a * p * R ^ 2 ≤ 1 / 32) :
    tiltConditioningProjectionMeanBound μ (Real.sqrt a) (2 * p) β r U R ≤ 16 * R * Real.sqrt p := by
  have hm := norm_tiltConditioningMean_le_radius r U hU R hA
  have hβs : ‖β - tiltConditioningMean μ r U R‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith)
  have h := conditioning_bounded_projection_prefactor_le hR hp ha hm hβs hprec
  unfold tiltConditioningProjectionMeanBound
  rw [Real.sq_sqrt ha.le, show 2 * (2 * p) = 4 * p by ring,
    show 4 * a * (2 * p) * R ^ 2 = 8 * a * p * R ^ 2 by ring]
  exact h

/-- Full odd-trace control with a fully explicit dimension-free projection tail prefactor. -/
theorem gaussianTiltMean_unbounded_odd_trace_precision_tail
    (a p c K R L : ℝ) (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hK1 : 1 ≤ K)
    (hR : 0 ≤ R) (hL1 : 1 ≤ L) (hLR : L ≤ R ^ 2)
    (β r : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (hβ : ‖β‖ ^ 2 ≤ L)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K)
    (hE : Real.exp (K - c * R ^ 2 / 2) ≤ 1 / 2)
    (herror : (14 * K / c) * Real.exp (K - c * R ^ 2 / 2) ≤ L)
    (hcenter : ∫ ω, U ω ∂μ = 0)
    (hcov : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ L)
    (hsmall : a * p * R ^ 2 ≤ 1 / 32) (hgauss : a * p ^ 2 ≤ c / 32) :
    MemLp (fun g => ⟪g, gaussianOddPart (gaussianTiltMean μ a (Real.sqrt a) β U) g⟫ / Real.sqrt a -
      ∑ i, secondMomentMatrix (μ := μ) U i i) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (fun g => ⟪g, gaussianOddPart (gaussianTiltMean μ a (Real.sqrt a) β U) g⟫ / Real.sqrt a -
        ∑ i, secondMomentMatrix (μ := μ) U i i) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
        ENNReal.ofReal (256 * p * L + (14 * K / c) * Real.exp (K - c * R ^ 2 / 2) +
          (Real.exp (2 * a * K / c) *
            ((2 * p / Real.sqrt c) * Real.exp (K - c * R ^ 2 / 2 + 2 * a ^ 2 * p * ‖β‖ ^ 2 / c) +
              (16 * R * Real.sqrt p) *
                Real.exp (K - c * R ^ 2 / 2 + 2 * a ^ 2 * (2 * p) * ‖β‖ ^ 2 / c))) / Real.sqrt a) := by
  have hr := gaussianTiltMean_unbounded_odd_trace_precision a p c K R L ha hp hc hK1 hR hL1 hLR
    β r U hU hβ hexp hK hE herror hcenter hcov (by linarith) hgauss
  have hA := (tiltConditioning_recentered_precision_data β r U hU c K R L hc hK1 hR hβ
    hexp hK hE herror hcenter hcov).1
  have hR1 : 1 ≤ R := by nlinarith
  have hβR : ‖β‖ ≤ R := by nlinarith [norm_nonneg β]
  have hP := tiltConditioningProjectionMeanBound_double_le a p R ha hp hR1 β r U hU hβR hA hsmall
  refine ⟨hr.1, hr.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  gcongr

end SqrtDiffusion.Posterior
