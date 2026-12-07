import SqrtDiffusion.Posterior.ChannelComplexTiltCovariance

/-! Closed local parameter neighborhoods and source scales for the actual channel continuation. -/

noncomputable section
open MeasureTheory
open scoped BigOperators RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]

/-- Closed final parameter bounds sit at half the open working radii. -/
def channelComplexTiltClosedDomain (K c : ℝ) : Set (EulerTiltParameter ι) :=
  {p | ‖p.1‖ ≤ eulerTiltCommonRadius c / (2 * K) ∧
       ‖p.2‖ ≤ eulerTiltCommonRadius c / (2 * Real.sqrt K)}

/-- Every boundary point of the final closed domain has a genuine open complex neighborhood. -/
theorem channelComplexTiltClosedDomain_subset_working {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c) :
    channelComplexTiltClosedDomain (ι := ι) K c ⊆ eulerTiltWorkingDomain K c :=
  fun _ hp => mem_eulerTiltWorkingDomain_of_half_radius hK hc hp.1 hp.2

/-- The single source radius depends only on fixed c and C. -/
def channelComplexTiltSourceRadius (c C : ℝ) : ℝ := eulerTiltCommonRadius c / (2 * C)

theorem channelComplexTiltSourceRadius_pos {c C : ℝ} (hc : 0 < c) (hC : 1 ≤ C) :
    0 < channelComplexTiltSourceRadius c C := by
  unfold channelComplexTiltSourceRadius
  exact div_pos (eulerTiltCommonRadius_pos hc) (by linarith)

/-- The source time/spatial scales imply the final closed bounds with K=C*d₁. -/
theorem channelComplexTilt_source_mem_closed {c C d₁ : ℝ} (hc : 0 < c) (hC : 1 ≤ C) (hd₁ : 1 ≤ d₁)
    {p : EulerTiltParameter ι}
    (hτ : ‖p.1‖ ≤ channelComplexTiltSourceRadius c C / d₁)
    (hΔ : ‖p.2‖ ≤ channelComplexTiltSourceRadius c C / Real.sqrt d₁) :
    p ∈ channelComplexTiltClosedDomain (C * d₁) c := by
  have hC₀ : 0 < C := by linarith
  have hd₁₀ : 0 < d₁ := by linarith
  have hsC : Real.sqrt C ≤ C := (Real.sqrt_le_left hC₀.le).2 (by nlinarith)
  have hsD : 0 < Real.sqrt d₁ := Real.sqrt_pos.2 hd₁₀
  constructor
  · convert hτ using 1
    unfold channelComplexTiltSourceRadius
    ring
  · have heq : channelComplexTiltSourceRadius c C / Real.sqrt d₁ =
        eulerTiltCommonRadius c / (2 * C * Real.sqrt d₁) := by
      unfold channelComplexTiltSourceRadius
      ring
    rw [heq] at hΔ
    have hden : 2 * Real.sqrt (C * d₁) ≤ 2 * C * Real.sqrt d₁ := by
      rw [Real.sqrt_mul hC₀.le]
      nlinarith
    exact hΔ.trans (div_le_div_of_nonneg_left (eulerTiltCommonRadius_pos hc).le
      (by positivity) hden)

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- Joint mean and covariance derivatives exist at all points of the closed half-radius domain. -/
theorem channelComplexTilt_closed_derivatives (s : ℝ) (z : EuclideanSpace ℝ ι)
    {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * channelComplexTiltStatistic prior s z x))
      (Channel.posterior prior s z))
    (hmoment : (∫ x, Real.exp (c * channelComplexTiltStatistic prior s z x)
      ∂Channel.posterior prior s z) ≤ Real.exp K)
    {p : EulerTiltParameter ι} (hp : p ∈ channelComplexTiltClosedDomain K c) :
    HasFDerivAt (channelComplexTiltMean prior s z)
      (fderiv ℂ (channelComplexTiltMean prior s z) p) p ∧
    (∀ i j, HasFDerivAt (fun q => channelComplexTiltCovariance prior s z q i j)
      (fderiv ℂ (fun q => channelComplexTiltCovariance prior s z q i j) p) p) := by
  have hworking := channelComplexTiltClosedDomain_subset_working hK hc hp
  exact ⟨hasFDerivAt_channelComplexTiltMean prior s z hK hc hexp hmoment hworking,
    fun i j => hasFDerivAt_channelComplexTiltCovariance prior s z hK hc hexp hmoment hworking i j⟩

/-- The actual mean correction and Frobenius covariance bounds hold throughout the final closed neighborhood. -/
theorem channelComplexTilt_closed_bounds (s : ℝ) (z : EuclideanSpace ℝ ι)
    {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * channelComplexTiltStatistic prior s z x))
      (Channel.posterior prior s z))
    (hmoment : (∫ x, Real.exp (c * channelComplexTiltStatistic prior s z x)
      ∂Channel.posterior prior s z) ≤ Real.exp K)
    {p : EulerTiltParameter ι} (hp : p ∈ channelComplexTiltClosedDomain K c) :
    ‖channelComplexTiltMean prior s z p - Complex.exp p.1 •
      realEuclideanComplexification (Channel.posteriorMean prior s z)‖ ≤
      3456 / (c * Real.sqrt c) * ‖p.1‖ * K * Real.sqrt K + 1152 / c * ‖p.2‖ * K ∧
    complexFrobeniusNorm (channelComplexTiltCovariance prior s z p) ≤ 270 * K / c := by
  have hworking := channelComplexTiltClosedDomain_subset_working hK hc hp
  exact ⟨norm_channelComplexTiltMean_sub_scaled_le prior s z hK hc hworking.1.le hworking.2.le hexp hmoment,
    complexFrobeniusNorm_channelComplexTiltCovariance_le prior s z hK hc hworking.1.le hworking.2.le hexp hmoment⟩

/-- Genuine joint complex differentiation of the pointwise actual normalized density. -/
theorem hasFDerivAt_channelComplexTiltDensity (s : ℝ) (z x : EuclideanSpace ℝ ι)
    {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hexp : Integrable (fun y => Real.exp (c * channelComplexTiltStatistic prior s z y))
      (Channel.posterior prior s z))
    (hmoment : (∫ y, Real.exp (c * channelComplexTiltStatistic prior s z y)
      ∂Channel.posterior prior s z) ≤ Real.exp K)
    {p : EulerTiltParameter ι} (hp : p ∈ eulerTiltWorkingDomain K c) :
    HasFDerivAt (fun q => channelComplexTiltDensity prior s z q x)
      (fderiv ℂ (fun q => channelComplexTiltDensity prior s z q x) p) p := by
  have hW := hasFDerivAt_eulerTiltWeight p (z - Channel.posteriorMean prior s z)
    (Channel.posteriorFluctuation prior s z x)
  have hZ := (hasFDerivAt_channelComplexTiltPartition prior s z hK hc hexp hp).2
  have hn := (channelComplexTilt_control prior s z hK hc hp.1.le hp.2.le hexp hmoment).2.2.1
  have hInv := (hasFDerivAt_inv hn).comp p hZ
  have hd : DifferentiableAt ℂ (fun q => channelComplexTiltDensity prior s z q x) p := by
    convert (hW.mul hInv).differentiableAt using 1
    funext q
    simp [channelComplexTiltDensity, channelComplexTiltExponent, channelComplexTiltPartition,
      normalizedDensity, partition, div_eq_mul_inv]
  exact hd.hasFDerivAt

/-- Source-scaled mean and covariance bounds quantify fixed c,C before all problem data. -/
theorem channelComplexTilt_source_bounds (s : ℝ) (z : EuclideanSpace ℝ ι)
    {c C d₁ : ℝ} (hc : 0 < c) (hC : 1 ≤ C) (hd₁ : 1 ≤ d₁)
    (hexp : Integrable (fun x => Real.exp (c * channelComplexTiltStatistic prior s z x))
      (Channel.posterior prior s z))
    (hmoment : (∫ x, Real.exp (c * channelComplexTiltStatistic prior s z x)
      ∂Channel.posterior prior s z) ≤ Real.exp (C * d₁))
    {p : EulerTiltParameter ι}
    (hτ : ‖p.1‖ ≤ channelComplexTiltSourceRadius c C / d₁)
    (hΔ : ‖p.2‖ ≤ channelComplexTiltSourceRadius c C / Real.sqrt d₁) :
    ‖channelComplexTiltMean prior s z p - Complex.exp p.1 •
      realEuclideanComplexification (Channel.posteriorMean prior s z)‖ ≤
      (3456 * C * Real.sqrt C / (c * Real.sqrt c)) * ‖p.1‖ * d₁ * Real.sqrt d₁ +
        (1152 * C / c) * ‖p.2‖ * d₁ ∧
    complexFrobeniusNorm (channelComplexTiltCovariance prior s z p) ≤ (270 * C / c) * d₁ := by
  have hK : 1 ≤ C * d₁ := by nlinarith
  have hp := channelComplexTilt_source_mem_closed hc hC hd₁ hτ hΔ
  obtain ⟨hm, hcov⟩ := channelComplexTilt_closed_bounds prior s z hK hc hexp hmoment hp
  have heq : 3456 / (c * Real.sqrt c) * ‖p.1‖ * (C * d₁) * Real.sqrt (C * d₁) +
      1152 / c * ‖p.2‖ * (C * d₁) =
      (3456 * C * Real.sqrt C / (c * Real.sqrt c)) * ‖p.1‖ * d₁ * Real.sqrt d₁ +
        (1152 * C / c) * ‖p.2‖ * d₁ := by
    rw [Real.sqrt_mul (by linarith : 0 ≤ C)]
    ring
  rw [heq] at hm
  exact ⟨hm, hcov.trans_eq (by ring)⟩

end SqrtDiffusion.Posterior
