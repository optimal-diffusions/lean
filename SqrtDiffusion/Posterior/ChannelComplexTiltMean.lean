import SqrtDiffusion.Posterior.ChannelComplexTilt

/-! Actual posterior mean continuation through the normalized complex Euler tilt. -/

noncomputable section
open MeasureTheory
open scoped BigOperators RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The actual normalized mean of the centered base signal, in complete complex Euclidean space. -/
def channelComplexTiltCenteredMean (s : ℝ) (z : EuclideanSpace ℝ ι)
    (p : EulerTiltParameter ι) : EuclideanSpace ℂ ι :=
  eulerTiltNormalizedMoment (Channel.posterior prior s z) (Channel.posteriorFluctuation prior s z)
    (z - Channel.posteriorMean prior s z)
    (fun x => realEuclideanComplexification (Channel.posteriorFluctuation prior s z x)) p

/-- The actual normalized posterior mean extension includes the channel time scaling. -/
def channelComplexTiltMean (s : ℝ) (z : EuclideanSpace ℝ ι)
    (p : EulerTiltParameter ι) : EuclideanSpace ℂ ι :=
  Complex.exp p.1 • (realEuclideanComplexification (Channel.posteriorMean prior s z) +
    channelComplexTiltCenteredMean prior s z p)

/-- Its real restriction is the complexification of the genuine real tilted centered mean. -/
theorem channelComplexTiltCenteredMean_real (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) :
    channelComplexTiltCenteredMean prior s z (channelComplexRealParameter τ Δ) =
      realEuclideanComplexification (channelEulerTiltMean prior s τ z Δ) := by
  have hnum : eulerTiltWeightedIntegral (Channel.posterior prior s z)
      (Channel.posteriorFluctuation prior s z) (z - Channel.posteriorMean prior s z)
      (fun x => realEuclideanComplexification (Channel.posteriorFluctuation prior s z x))
      (channelComplexRealParameter τ Δ) =
      realEuclideanComplexification (∫ x, Real.exp (channelEulerTiltExponent prior s τ z Δ x) •
        Channel.posteriorFluctuation prior s z x ∂Channel.posterior prior s z) := by
    rw [← integral_realEuclideanComplexification (integrable_channelEuler_weighted_fluctuation prior s τ z Δ)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by
      change Complex.exp (channelComplexTiltExponent prior s z (channelComplexRealParameter τ Δ) x) • _ = _
      rw [channelComplexTiltExponent_real, ← Complex.ofReal_exp]
      change (Real.exp (channelEulerTiltExponent prior s τ z Δ x) : ℂ) •
        realEuclideanComplexification (Channel.posteriorFluctuation prior s z x) =
        realEuclideanComplexification (Real.exp (channelEulerTiltExponent prior s τ z Δ x) •
          Channel.posteriorFluctuation prior s z x)
      rw [map_smul]
      ext i
      simp [realEuclideanComplexification])
  unfold channelComplexTiltCenteredMean eulerTiltNormalizedMoment
  rw [hnum]
  change (channelComplexTiltPartition prior s z (channelComplexRealParameter τ Δ))⁻¹ • _ = _
  rw [channelComplexTiltPartition_real]
  unfold channelEulerTiltMean
  rw [map_smul]
  ext i
  simp [realEuclideanComplexification, Complex.ofReal_inv]

/-- The real restriction equals the actual later normalized posterior mean. -/
theorem channelComplexTiltMean_real (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) :
    channelComplexTiltMean prior s z (channelComplexRealParameter τ Δ) =
      realEuclideanComplexification
        (Channel.posteriorMean prior (s + τ) (channelEulerPoint prior s τ z Δ)) := by
  rw [posteriorMean_channelEuler]
  unfold channelComplexTiltMean
  rw [channelComplexTiltCenteredMean_real, map_smul, map_add]
  ext i
  simp [channelComplexRealParameter, realEuclideanComplexification, Complex.ofReal_exp]

/-- The normalized complex centered mean is an actual integrable density moment on closed radii. -/
theorem channelComplexTiltCenteredMean_eq_integral (s : ℝ) (z : EuclideanSpace ℝ ι)
    {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c) {p : EulerTiltParameter ι}
    (hτ : ‖p.1‖ ≤ eulerTiltCommonRadius c / K)
    (hΔ : ‖p.2‖ ≤ eulerTiltCommonRadius c / Real.sqrt K)
    (hexp : Integrable (fun x => Real.exp (c * channelComplexTiltStatistic prior s z x))
      (Channel.posterior prior s z)) :
    Integrable (fun x => channelComplexTiltDensity prior s z p x •
      realEuclideanComplexification (Channel.posteriorFluctuation prior s z x))
      (Channel.posterior prior s z) ∧
    channelComplexTiltCenteredMean prior s z p = ∫ x, channelComplexTiltDensity prior s z p x •
      realEuclideanComplexification (Channel.posteriorFluctuation prior s z x)
      ∂Channel.posterior prior s z := by
  have hW := memLp_eulerTiltWeight_sub_one (z - Channel.posteriorMean prior s z)
    (measurable_channelComplexTilt_signal prior s z) hK hc hτ hΔ hexp
  have hU := memLp_realEuclideanComplexification
    (memLp_eulerTilt_signal_two (z - Channel.posteriorMean prior s z)
      (measurable_channelComplexTilt_signal prior s z) hc hexp)
  have hi := integrable_smul_of_memLp_two (memLp_of_memLp_sub_one hW) hU
  exact eulerTiltNormalizedMoment_eq_integral (z - Channel.posteriorMean prior s z)
    (fun x => realEuclideanComplexification (Channel.posteriorFluctuation prior s z x)) p hi

/-- Genuine joint complex differentiation of the actual normalized centered mean. -/
theorem hasFDerivAt_channelComplexTiltCenteredMean (s : ℝ) (z : EuclideanSpace ℝ ι)
    {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * channelComplexTiltStatistic prior s z x))
      (Channel.posterior prior s z))
    (hmoment : (∫ x, Real.exp (c * channelComplexTiltStatistic prior s z x)
      ∂Channel.posterior prior s z) ≤ Real.exp K)
    {p : EulerTiltParameter ι} (hp : p ∈ eulerTiltWorkingDomain K c) :
    HasFDerivAt (channelComplexTiltCenteredMean prior s z)
      (fderiv ℂ (channelComplexTiltCenteredMean prior s z) p) p := by
  have hU := measurable_channelComplexTilt_signal prior s z
  have hV : AEStronglyMeasurable
      (fun x => realEuclideanComplexification (Channel.posteriorFluctuation prior s z x))
      (Channel.posterior prior s z) :=
    realEuclideanComplexification.continuous.comp_aestronglyMeasurable hU.aestronglyMeasurable
  have hgrowth : ∀ᵐ x ∂Channel.posterior prior s z,
      ‖realEuclideanComplexification (Channel.posteriorFluctuation prior s z x)‖ ≤
        1 * (1 + channelComplexTiltStatistic prior s z x) :=
    Filter.Eventually.of_forall (fun x => by simpa only [one_mul, channelComplexTiltStatistic] using
      (eulerTilt_complexified_signal_growth (z - Channel.posteriorMean prior s z)
        (Channel.posteriorFluctuation prior s z x)))
  exact (hasFDerivAt_eulerTiltNormalizedMoment (z - Channel.posteriorMean prior s z) hU hV hK hc
    (by norm_num) hgrowth hexp hmoment hp).2.differentiableAt.hasFDerivAt

/-- The scaled actual mean extension is genuinely jointly complex Fréchet differentiable. -/
theorem hasFDerivAt_channelComplexTiltMean (s : ℝ) (z : EuclideanSpace ℝ ι)
    {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * channelComplexTiltStatistic prior s z x))
      (Channel.posterior prior s z))
    (hmoment : (∫ x, Real.exp (c * channelComplexTiltStatistic prior s z x)
      ∂Channel.posterior prior s z) ≤ Real.exp K)
    {p : EulerTiltParameter ι} (hp : p ∈ eulerTiltWorkingDomain K c) :
    HasFDerivAt (channelComplexTiltMean prior s z)
      (fderiv ℂ (channelComplexTiltMean prior s z) p) p := by
  have hζ := hasFDerivAt_channelComplexTiltCenteredMean prior s z hK hc hexp hmoment hp
  have hE := (Complex.hasDerivAt_exp p.1).comp_hasFDerivAt p
    (ContinuousLinearMap.fst ℂ ℂ (EuclideanSpace ℂ ι)).hasFDerivAt
  have h := hE.smul ((hasFDerivAt_const (realEuclideanComplexification (Channel.posteriorMean prior s z)) p).add hζ)
  exact h.differentiableAt.hasFDerivAt

/-- Scalar analytic paths for the actual mean extension, rather than an unproved multivariate power series claim. -/
theorem analyticOnNhd_channelComplexTiltMean_path (s : ℝ) (z : EuclideanSpace ℝ ι)
    {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * channelComplexTiltStatistic prior s z x))
      (Channel.posterior prior s z))
    (hmoment : (∫ x, Real.exp (c * channelComplexTiltStatistic prior s z x)
      ∂Channel.posterior prior s z) ≤ Real.exp K)
    {g : ℂ → EulerTiltParameter ι} {a : Set ℂ} (ha : IsOpen a)
    (hg : DifferentiableOn ℂ g a) (hmap : Set.MapsTo g a (eulerTiltWorkingDomain K c)) :
    AnalyticOnNhd ℂ (fun θ => channelComplexTiltMean prior s z (g θ)) a := by
  have hm : DifferentiableOn ℂ (channelComplexTiltMean prior s z) (eulerTiltWorkingDomain K c) := by
    intro p hp
    exact (hasFDerivAt_channelComplexTiltMean prior s z hK hc hexp hmoment hp).differentiableAt.differentiableWithinAt
  exact (hm.comp hg hmap).analyticOnNhd ha

/-- The actual mean correction has the source time/spatial scales, with explicit dimension-free constants. -/
theorem norm_channelComplexTiltMean_sub_scaled_le (s : ℝ) (z : EuclideanSpace ℝ ι)
    {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c) {p : EulerTiltParameter ι}
    (hτ : ‖p.1‖ ≤ eulerTiltCommonRadius c / K)
    (hΔ : ‖p.2‖ ≤ eulerTiltCommonRadius c / Real.sqrt K)
    (hexp : Integrable (fun x => Real.exp (c * channelComplexTiltStatistic prior s z x))
      (Channel.posterior prior s z))
    (hmoment : (∫ x, Real.exp (c * channelComplexTiltStatistic prior s z x)
      ∂Channel.posterior prior s z) ≤ Real.exp K) :
    ‖channelComplexTiltMean prior s z p - Complex.exp p.1 •
      realEuclideanComplexification (Channel.posteriorMean prior s z)‖ ≤
      3456 / (c * Real.sqrt c) * ‖p.1‖ * K * Real.sqrt K + 1152 / c * ‖p.2‖ * K := by
  have hζ := norm_mean_eulerTilt_le (z - Channel.posteriorMean prior s z)
    (measurable_channelComplexTilt_signal prior s z) hK hc hτ hΔ hexp hmoment
    (integral_channelComplexTilt_signal prior s z)
  have hζ' : ‖channelComplexTiltCenteredMean prior s z p‖ ≤
      1152 / (c * Real.sqrt c) * ‖p.1‖ * K * Real.sqrt K + 384 / c * ‖p.2‖ * K := by
    rw [(channelComplexTiltCenteredMean_eq_integral prior s z hK hc hτ hΔ hexp).2]
    exact hζ
  have hv := norm_cexp_le_three_of_norm_le_one (eulerTilt_commonRadius_parameters hK hc hτ hΔ).1
  have heq : channelComplexTiltMean prior s z p - Complex.exp p.1 •
      realEuclideanComplexification (Channel.posteriorMean prior s z) =
      Complex.exp p.1 • channelComplexTiltCenteredMean prior s z p := by
    unfold channelComplexTiltMean
    module
  rw [heq, norm_smul]
  have h := mul_le_mul hv hζ' (norm_nonneg _) (by norm_num)
  exact h.trans_eq (by ring)

end SqrtDiffusion.Posterior
