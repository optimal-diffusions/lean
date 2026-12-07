import SqrtDiffusion.Posterior.ChannelComplexTiltLocal
import SqrtDiffusion.Posterior.EulerSpatialShift

/-! Actual real posterior recentering and persistence of the local exponential moment. -/

noncomputable section
open MeasureTheory
open scoped BigOperators RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- At zero time offset the real Euler point is exactly the spatially shifted observation. -/
theorem channelEulerPoint_zero (s : ℝ) (z Δ : EuclideanSpace ℝ ι) :
    channelEulerPoint prior s 0 z Δ = z + Δ := by simp [channelEulerPoint]

/-- The actual spatial posterior is the positive normalized Euler spatial density law. -/
theorem posterior_spatial_eq_realEulerMeasure (s : ℝ) (z Δ : EuclideanSpace ℝ ι) :
    Channel.posterior prior s (z + Δ) =
      positiveWeightMeasure (Channel.posterior prior s z)
        (realEulerSpatialDensity (Channel.posterior prior s z) (Channel.posteriorFluctuation prior s z) Δ) := by
  have h := posterior_channelEuler_eq_withDensity prior s 0 z Δ
  rw [add_zero, channelEulerPoint_zero] at h
  have heq (x : EuclideanSpace ℝ ι) : channelEulerTiltExponent prior s 0 z Δ x =
      ⟪Δ, Channel.posteriorFluctuation prior s z x⟫ := by
    simp [channelEulerTiltExponent, channelEulerExponent]
  simp only [positiveWeightMeasure, realEulerSpatialDensity]
  simpa only [heq] using h

/-- The spatial tilted centered mean equals the actual shifted-posterior Bochner mean of U. -/
theorem channelEulerTiltMean_zero_eq_integral_spatial (s : ℝ) (z Δ : EuclideanSpace ℝ ι) :
    channelEulerTiltMean prior s 0 z Δ = ∫ x, Channel.posteriorFluctuation prior s z x
      ∂Channel.posterior prior s (z + Δ) := by
  simpa only [add_zero, channelEulerPoint_zero] using
    channelEulerTiltMean_eq_integral_later prior s 0 z Δ

/-- The residual is recentered by the actual tilted mean, with no residual norm bound. -/
theorem channel_spatial_residual (s : ℝ) (z Δ : EuclideanSpace ℝ ι) :
    z + Δ - Channel.posteriorMean prior s (z + Δ) =
      (z - Channel.posteriorMean prior s z) + Δ - channelEulerTiltMean prior s 0 z Δ := by
  have h := posteriorMean_channelEuler prior s 0 z Δ
  simp only [add_zero, channelEulerPoint_zero, Real.exp_zero, one_smul] at h
  rw [h]
  module

/-- The actual shifted-posterior fluctuation is exactly U minus its actual shifted mean. -/
theorem channel_spatial_fluctuation (s : ℝ) (z Δ x : EuclideanSpace ℝ ι) :
    Channel.posteriorFluctuation prior s (z + Δ) x =
      Channel.posteriorFluctuation prior s z x - channelEulerTiltMean prior s 0 z Δ := by
  simpa only [add_zero, channelEulerPoint_zero, Real.exp_zero, one_smul] using
    channelEuler_fluctuation_later prior s 0 z Δ x

/-- The exponential moment persists under the actual real spatial posterior, with genuine integrability. -/
theorem channelComplexTilt_recentered_exponential_bound (s : ℝ) (z Δ : EuclideanSpace ℝ ι)
    {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hΔ : ‖Δ‖ ≤ eulerTiltCommonRadius c / Real.sqrt K)
    (hexp : Integrable (fun x => Real.exp (c * channelComplexTiltStatistic prior s z x))
      (Channel.posterior prior s z))
    (hmoment : (∫ x, Real.exp (c * channelComplexTiltStatistic prior s z x)
      ∂Channel.posterior prior s z) ≤ Real.exp K) :
    Integrable (fun x => Real.exp ((c / 6) * channelComplexTiltStatistic prior s (z + Δ) x))
      (Channel.posterior prior s (z + Δ)) ∧
    (∫ x, Real.exp ((c / 6) * channelComplexTiltStatistic prior s (z + Δ) x)
      ∂Channel.posterior prior s (z + Δ)) ≤ Real.exp ((17 + c) * K) := by
  have h := realEulerSpatialMeasure_recentered_exponential_bound
    (z - Channel.posteriorMean prior s z) Δ (measurable_channelComplexTilt_signal prior s z)
    hK hc hΔ hexp hmoment
  have hν : positiveWeightMeasure (Channel.posterior prior s z)
      (realEulerSpatialDensity (Channel.posterior prior s z) (Channel.posteriorFluctuation prior s z) Δ) =
      Channel.posterior prior s (z + Δ) := (posterior_spatial_eq_realEulerMeasure prior s z Δ).symm
  rw [hν] at h
  dsimp only at h
  rw [← channelEulerTiltMean_zero_eq_integral_spatial] at h
  have heq (x : EuclideanSpace ℝ ι) : channelComplexTiltStatistic prior s (z + Δ) x =
      eulerTiltStatistic ((z - Channel.posteriorMean prior s z) + Δ - channelEulerTiltMean prior s 0 z Δ)
        (Channel.posteriorFluctuation prior s z x - channelEulerTiltMean prior s 0 z Δ) := by
    unfold channelComplexTiltStatistic
    rw [channel_spatial_residual, channel_spatial_fluctuation]
  simpa only [heq] using h.2.2

/-- The single fixed source radius also gives the actual posterior persistence conclusion at source scales. -/
theorem channelComplexTilt_source_recentered_exponential_bound (s : ℝ) (z Δ : EuclideanSpace ℝ ι)
    {c C d₁ : ℝ} (hc : 0 < c) (hC : 1 ≤ C) (hd₁ : 1 ≤ d₁)
    (hΔ : ‖Δ‖ ≤ channelComplexTiltSourceRadius c C / Real.sqrt d₁)
    (hexp : Integrable (fun x => Real.exp (c * channelComplexTiltStatistic prior s z x))
      (Channel.posterior prior s z))
    (hmoment : (∫ x, Real.exp (c * channelComplexTiltStatistic prior s z x)
      ∂Channel.posterior prior s z) ≤ Real.exp (C * d₁)) :
    Integrable (fun x => Real.exp ((c / 6) * channelComplexTiltStatistic prior s (z + Δ) x))
      (Channel.posterior prior s (z + Δ)) ∧
    (∫ x, Real.exp ((c / 6) * channelComplexTiltStatistic prior s (z + Δ) x)
      ∂Channel.posterior prior s (z + Δ)) ≤ Real.exp (((17 + c) * C) * d₁) := by
  have hK : 1 ≤ C * d₁ := by nlinarith
  have hτ : ‖(0 : ℂ)‖ ≤ channelComplexTiltSourceRadius c C / d₁ := by
    rw [norm_zero]
    exact div_nonneg (channelComplexTiltSourceRadius_pos hc hC).le (by linarith)
  have hp := channelComplexTilt_source_mem_closed (ι := ι) hc hC hd₁ (p := (0, realEuclideanComplexification Δ))
    hτ (by simpa only [realEuclideanComplexification.norm_map] using hΔ)
  have hworking := channelComplexTiltClosedDomain_subset_working hK hc hp
  have hΔ' : ‖Δ‖ ≤ eulerTiltCommonRadius c / Real.sqrt (C * d₁) := by
    simpa only [realEuclideanComplexification.norm_map] using hworking.2.le
  have h := channelComplexTilt_recentered_exponential_bound prior s z Δ hK hc hΔ' hexp hmoment
  simpa only [mul_assoc] using h

end SqrtDiffusion.Posterior
