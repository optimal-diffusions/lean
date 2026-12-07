import SqrtDiffusion.Posterior.SegmentTiltKLBounds
import SqrtDiffusion.Posterior.ChannelEulerCovariance
import SqrtDiffusion.Posterior.InterpolationCovariance

/-! # Concrete quantitative spatial segment and signed posterior KL bounds -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- Every spatial segment law is the actual Gaussian posterior at its query point. -/
theorem posterior_spatial_eq_segmentTiltMeasure (u θ : ℝ) (x Δ : EuclideanSpace ℝ ι) :
    Channel.posterior prior u (x + θ • Δ) =
      segmentTiltMeasure (Channel.posterior prior u x) θ Δ (Channel.posteriorFluctuation prior u x) := by
  rw [posterior_spatial_eq_tilted, segmentTiltMeasure_eq_tilted]
  congr 1
  funext y
  simp only [inner_smul_left, RCLike.conj_to_real]

/-- The actual segment mean is the normalized posterior-mean offset at the same time. -/
theorem segmentTiltMean_posteriorFluctuation_eq_offset (u θ : ℝ) (x Δ : EuclideanSpace ℝ ι) :
    segmentTiltMean (Channel.posterior prior u x) θ Δ (Channel.posteriorFluctuation prior u x) =
      Channel.posteriorMean prior u (x + θ • Δ) - Channel.posteriorMean prior u x := by
  rw [segmentTiltMean, ← posterior_spatial_eq_segmentTiltMeasure]
  have h := integral_posteriorFluctuation_other prior u u (x + θ • Δ) x
  simpa only [sub_self, Real.exp_zero, one_smul] using h

/-- Centering an old fluctuation under a new same-time posterior gives its actual covariance. -/
theorem realCenteredSecondMoment_posteriorFluctuation (u : ℝ) (x z : EuclideanSpace ℝ ι) :
    realCenteredSecondMoment (Channel.posterior prior u z) (Channel.posteriorFluctuation prior u x) =
      channelCovarianceMatrix prior u z := by
  have hU : Integrable (Channel.posteriorFluctuation prior u x) (Channel.posterior prior u z) :=
    (((Channel.memLp_posterior_nat prior u z 2).const_smul (Real.exp u)).sub (memLp_const _)).integrable (by norm_num)
  unfold realCenteredSecondMoment
  rw [realCoordinateMean_eq_integral _ hU, integral_posteriorFluctuation_other prior u u z x]
  simp only [sub_self, Real.exp_zero, one_smul]
  have heq : (fun y => Channel.posteriorFluctuation prior u x y -
      (Channel.posteriorMean prior u z - Channel.posteriorMean prior u x)) =
      Channel.posteriorFluctuation prior u z := by
    funext y
    unfold Channel.posteriorFluctuation
    abel
  rw [heq, ← channelCovarianceMatrix_eq_secondMomentMatrix]

/-- Actual posterior covariance control along every point of the spatial segment. -/
theorem posterior_spatial_covariance_le_three (u θ c K R L : ℝ) (hc : 0 < c)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hR : 0 ≤ R) (hL : 1 ≤ L)
    (x Δ : EuclideanSpace ℝ ι) (hΔ : ‖Δ‖ * R ≤ Real.log 2)
    (htail : (4 / c) * Real.exp (‖Δ‖ ^ 2 / c + K - c * R ^ 2 / 2) ≤ 1)
    (hexp : Integrable (fun y => Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2))
      (Channel.posterior prior u x))
    (hK : ∫ y, Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2)
      ∂Channel.posterior prior u x ≤ Real.exp K)
    (hcov : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u x)) ≤ L) :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (x + θ • Δ))) ≤ 3 * L := by
  have hcov' : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := Channel.posterior prior u x)
      (Channel.posteriorFluctuation prior u x))) ≤ L := by
    rw [← channelCovarianceMatrix_eq_secondMomentMatrix]
    exact hcov
  have h := sqrt_covariance_segmentTiltMeasure_le_three θ c K R L hc hθ hR hL Δ hΔ htail
    (Channel.posteriorFluctuation prior u x) (by unfold Channel.posteriorFluctuation; fun_prop)
    hexp hK (Channel.integral_posteriorFluctuation prior u x) hcov'
  rw [← posterior_spatial_eq_segmentTiltMeasure, realCenteredSecondMoment_posteriorFluctuation] at h
  exact h

/-- Every pair of actual normalized posterior means on the segment has the same Lipschitz bound. -/
theorem posterior_spatial_mean_sub_le (u θ₁ θ₂ c K R L : ℝ) (hc : 0 < c)
    (hθ₁ : θ₁ ∈ Set.Icc (0 : ℝ) 1) (hθ₂ : θ₂ ∈ Set.Icc (0 : ℝ) 1)
    (hR : 0 ≤ R) (hL : 1 ≤ L) (x Δ : EuclideanSpace ℝ ι)
    (hΔ : ‖Δ‖ * R ≤ Real.log 2)
    (htail : (4 / c) * Real.exp (‖Δ‖ ^ 2 / c + K - c * R ^ 2 / 2) ≤ 1)
    (hexp : Integrable (fun y => Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2))
      (Channel.posterior prior u x))
    (hK : ∫ y, Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2)
      ∂Channel.posterior prior u x ≤ Real.exp K)
    (hcov : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u x)) ≤ L) :
    ‖Channel.posteriorMean prior u (x + θ₂ • Δ) - Channel.posteriorMean prior u (x + θ₁ • Δ)‖ ≤
      3 * L * |θ₂ - θ₁| * ‖Δ‖ := by
  have hcov' : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := Channel.posterior prior u x)
      (Channel.posteriorFluctuation prior u x))) ≤ L := by
    rw [← channelCovarianceMatrix_eq_secondMomentMatrix]
    exact hcov
  have h := norm_segmentTiltMean_sub_le θ₁ θ₂ c K R L hc hθ₁ hθ₂ hR hL Δ hΔ htail
    (Channel.posteriorFluctuation prior u x) (by unfold Channel.posteriorFluctuation; fun_prop)
    hexp hK (Channel.integral_posteriorFluctuation prior u x) hcov'
  simp_rw [segmentTiltMean_posteriorFluctuation_eq_offset] at h
  have heq : (Channel.posteriorMean prior u (x + θ₂ • Δ) - Channel.posteriorMean prior u x) -
      (Channel.posteriorMean prior u (x + θ₁ • Δ) - Channel.posteriorMean prior u x) =
      Channel.posteriorMean prior u (x + θ₂ • Δ) - Channel.posteriorMean prior u (x + θ₁ • Δ) := by abel
  rwa [heq] at h

theorem log_posterior_spatial_partition_le (u θ c K R L : ℝ) (hc : 0 < c)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hR : 0 ≤ R) (hL : 1 ≤ L)
    (x Δ : EuclideanSpace ℝ ι) (hΔ : ‖Δ‖ * R ≤ Real.log 2)
    (htail : (4 / c) * Real.exp (‖Δ‖ ^ 2 / c + K - c * R ^ 2 / 2) ≤ 1)
    (hexp : Integrable (fun y => Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2))
      (Channel.posterior prior u x))
    (hK : ∫ y, Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2)
      ∂Channel.posterior prior u x ≤ Real.exp K)
    (hcov : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u x)) ≤ L) :
    Real.log (segmentTiltPartition (Channel.posterior prior u x) θ Δ
      (Channel.posteriorFluctuation prior u x)) ≤ 3 * L * θ ^ 2 * ‖Δ‖ ^ 2 := by
  have hcov' : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := Channel.posterior prior u x)
      (Channel.posteriorFluctuation prior u x))) ≤ L := by
    rw [← channelCovarianceMatrix_eq_secondMomentMatrix]
    exact hcov
  exact log_segmentTiltPartition_le θ c K R L hc hθ hR hL Δ hΔ htail
    (Channel.posteriorFluctuation prior u x) (by unfold Channel.posteriorFluctuation; fun_prop)
    hexp hK (Channel.integral_posteriorFluctuation prior u x) hcov'

/-- Every starting posterior obeys the signed spatial KL bound; all its KLs are proved finite. -/
theorem toReal_klDiv_posterior_spatial_shift_le (s u c K R L : ℝ) (hc : 0 < c)
    (hR : 0 ≤ R) (hL : 1 ≤ L) (z x Δ : EuclideanSpace ℝ ι)
    (hΔ : ‖Δ‖ * R ≤ Real.log 2)
    (htail : (4 / c) * Real.exp (‖Δ‖ ^ 2 / c + K - c * R ^ 2 / 2) ≤ 1)
    (hexp : Integrable (fun y => Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2))
      (Channel.posterior prior u x))
    (hK : ∫ y, Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2)
      ∂Channel.posterior prior u x ≤ Real.exp K)
    (hcov : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u x)) ≤ L) :
    (klDiv (Channel.posterior prior s z) (Channel.posterior prior u (x + Δ))).toReal ≤
      (klDiv (Channel.posterior prior s z) (Channel.posterior prior u x)).toReal +
        ⟪Δ, Channel.posteriorMean prior u x - Real.exp (u - s) • Channel.posteriorMean prior s z⟫ +
        3 * L * ‖Δ‖ ^ 2 := by
  rw [toReal_klDiv_posterior_spatial_threepoint]
  have h := log_posterior_spatial_partition_le prior u 1 c K R L hc (by constructor <;> norm_num)
    hR hL x Δ hΔ htail hexp hK hcov
  simp only [segmentTiltPartition, segmentTiltWeight, one_mul, one_pow] at h
  rw [inner_sub_right, inner_sub_right]
  linarith

end SqrtDiffusion.Posterior
