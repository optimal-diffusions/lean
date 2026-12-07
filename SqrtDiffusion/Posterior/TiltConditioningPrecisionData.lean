import SqrtDiffusion.Posterior.TiltConditioningCovariance
import SqrtDiffusion.Posterior.TiltConditioningTransport
import SqrtDiffusion.Posterior.GaussianPrecisionBounds

/-! # Actual conditioned-law hypotheses for bounded Gaussian precision estimates -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [Fintype ι] [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
theorem tiltConditioning_cutoff_of_exp_le_half (c K R : ℝ)
    (hE : Real.exp (K - c * R ^ 2 / 2) ≤ 1 / 2) : K + Real.log 2 ≤ c * R ^ 2 / 2 := by
  have he : Real.exp (K - c * R ^ 2 / 2) ≤ Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    simpa only [one_div] using hE
  have h := Real.exp_le_exp.mp he
  linarith

/-- The actual conditioning mean's rank-one norm is absorbed by the covariance error ledger. -/
theorem tiltConditioningMean_sq_le_error (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (c K R : ℝ)
    (hc : 0 < c) (hK1 : 1 ≤ K) (hR : 0 ≤ R)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K)
    (hE : Real.exp (K - c * R ^ 2 / 2) ≤ 1 / 2) (hcenter : ∫ ω, U ω ∂μ = 0) :
    ‖tiltConditioningMean μ r U R‖ ^ 2 ≤ (14 * K / c) * Real.exp (K - c * R ^ 2 / 2) := by
  let E := Real.exp (K - c * R ^ 2 / 2)
  have hcut := tiltConditioning_cutoff_of_exp_le_half c K R hE
  have hcut' : K + Real.log 2 ≤ c * R ^ 2 := by
    nlinarith [mul_nonneg hc.le (sq_nonneg R)]
  have hm := norm_tiltConditioningMean_le r U hU c K R hc hR hexp hK hcut' hcenter
  have hs := pow_le_pow_left₀ (norm_nonneg _) hm 2
  have heq : ((2 / Real.sqrt c) * E) ^ 2 = (4 / c) * E ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt hc.le]; ring
  change ‖tiltConditioningMean μ r U R‖ ^ 2 ≤ ((2 / Real.sqrt c) * E) ^ 2 at hs
  rw [heq] at hs
  have hEsq : E ^ 2 ≤ E / 2 := by nlinarith [Real.exp_nonneg (K - c * R ^ 2 / 2)]
  have hsmall := mul_le_mul_of_nonneg_left hEsq (show 0 ≤ 4 / c by positivity)
  apply hs.trans (hsmall.trans ?_)
  have hcoef : 2 / c ≤ 14 * K / c := by gcongr; linarith
  convert mul_le_mul_of_nonneg_right hcoef (Real.exp_nonneg _) using 1; ring

/-- Natural exponential and covariance inputs supply the actual recentered bounded data. -/
theorem tiltConditioning_recentered_precision_data (β r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (c K R L : ℝ)
    (hc : 0 < c) (hK1 : 1 ≤ K) (hR : 0 ≤ R)
    (hβ : ‖β‖ ^ 2 ≤ L)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K)
    (hE : Real.exp (K - c * R ^ 2 / 2) ≤ 1 / 2)
    (herror : (14 * K / c) * Real.exp (K - c * R ^ 2 / 2) ≤ L)
    (hcenter : ∫ ω, U ω ∂μ = 0)
    (hcov : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ L) :
    μ (tiltConditioningSet r U R) ≠ 0 ∧
      ‖tiltConditioningMean μ r U R‖ ^ 2 ≤ (14 * K / c) * Real.exp (K - c * R ^ 2 / 2) ∧
      (∀ᵐ ω ∂tiltConditioningLaw μ r U R,
        ‖tiltConditioningCenteredSignal μ r U R ω‖ ≤ 2 * R ∧
        |⟪r, tiltConditioningCenteredSignal μ r U R ω⟫| ≤ (2 * R) ^ 2) ∧
      ‖β - tiltConditioningMean μ r U R‖ ^ 2 ≤ 4 * L ∧
      Real.sqrt (frobeniusSq (secondMomentMatrix (μ := tiltConditioningLaw μ r U R)
        (tiltConditioningCenteredSignal μ r U R))) ≤
          Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) +
            (14 * K / c) * Real.exp (K - c * R ^ 2 / 2) ∧
      Real.sqrt (frobeniusSq (secondMomentMatrix (μ := tiltConditioningLaw μ r U R)
        (tiltConditioningCenteredSignal μ r U R))) ≤ 2 * L ∧
      |(∑ i, secondMomentMatrix (μ := tiltConditioningLaw μ r U R)
        (tiltConditioningCenteredSignal μ r U R) i i) -
        ∑ i, secondMomentMatrix (μ := μ) U i i| ≤
          (14 * K / c) * Real.exp (K - c * R ^ 2 / 2) := by
  have hcut := tiltConditioning_cutoff_of_exp_le_half c K R hE
  have hcut' : K + Real.log 2 ≤ c * R ^ 2 := by
    nlinarith [mul_nonneg hc.le (sq_nonneg R)]
  have hmass := real_measure_tiltConditioningSet_ge_half r U hU c K R hc hR hexp hK hcut'
  have hA : μ (tiltConditioningSet r U R) ≠ 0 := by
    intro h; simp only [measureReal_def, h, ENNReal.toReal_zero] at hmass; norm_num at hmass
  have hm := tiltConditioningMean_sq_le_error r U hU c K R hc hK1 hR hexp hK hE hcenter
  have hmn := norm_tiltConditioningMean_le_radius r U hU R hA
  have hmp := abs_inner_tiltConditioningMean_le_radius_sq r U hU R hA
  have hbound : ∀ᵐ ω ∂tiltConditioningLaw μ r U R,
      ‖tiltConditioningCenteredSignal μ r U R ω‖ ≤ 2 * R ∧
      |⟪r, tiltConditioningCenteredSignal μ r U R ω⟫| ≤ (2 * R) ^ 2 :=
    (ae_tiltConditioningCenteredSignal_bounds (μ := μ) r U hU R).mono fun ω hω =>
    ⟨hω.1.trans (by linarith), hω.2.trans (by nlinarith [sq_nonneg R])⟩
  have hβshift : ‖β - tiltConditioningMean μ r U R‖ ^ 2 ≤ 4 * L := by
    have hs := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le β (tiltConditioningMean μ r U R)) 2
    nlinarith [hm.trans herror, sq_nonneg (‖β‖ - ‖tiltConditioningMean μ r U R‖)]
  obtain ⟨hF, htrace⟩ := tiltConditioning_covariance_trace_error_le r U hU c K R hc hK1 hR
    hexp hK hcut hcenter
  rw [← secondMoment_tiltConditioningCenteredSignal_eq r U hU R] at hF htrace
  have htriangle := sqrt_frobeniusSq_add_le
    (fun i j => secondMomentMatrix (μ := tiltConditioningLaw μ r U R)
      (tiltConditioningCenteredSignal μ r U R) i j - secondMomentMatrix (μ := μ) U i j)
    (secondMomentMatrix (μ := μ) U)
  simp only [sub_add_cancel] at htriangle
  have hFsum := htriangle.trans (add_le_add hF le_rfl)
  have hFbound : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := tiltConditioningLaw μ r U R)
      (tiltConditioningCenteredSignal μ r U R))) ≤
      Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) +
        (14 * K / c) * Real.exp (K - c * R ^ 2 / 2) := by linarith
  exact ⟨hA, hm, hbound, hβshift, hFbound, hFbound.trans (by linarith), htrace⟩

end SqrtDiffusion.Posterior
