import SqrtDiffusion.Posterior.ChannelComplexTiltLocal

/-! Weak analytic continuation through genuine integrals of bounded measurable observables. -/

noncomputable section
open MeasureTheory
open scoped BigOperators RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- An actual density integral of a fixed complex observable. -/
def channelComplexTiltExpectation (s : ℝ) (z : EuclideanSpace ℝ ι)
    (f : EuclideanSpace ℝ ι → ℂ) (p : EulerTiltParameter ι) : ℂ :=
  ∫ x, channelComplexTiltDensity prior s z p x * f x ∂Channel.posterior prior s z

/-- Bounded observables have actual integrable weighted expectations, equal to normalized moments. -/
theorem channelComplexTiltExpectation_eq_normalizedMoment (s : ℝ) (z : EuclideanSpace ℝ ι)
    (f : EuclideanSpace ℝ ι → ℂ) (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B) (hfb : ∀ x, ‖f x‖ ≤ B)
    {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * channelComplexTiltStatistic prior s z x))
      (Channel.posterior prior s z)) {p : EulerTiltParameter ι} (hp : p ∈ eulerTiltWorkingDomain K c) :
    Integrable (fun x => channelComplexTiltDensity prior s z p x * f x) (Channel.posterior prior s z) ∧
    channelComplexTiltExpectation prior s z f p = eulerTiltNormalizedMoment
      (Channel.posterior prior s z) (Channel.posteriorFluctuation prior s z)
      (z - Channel.posteriorMean prior s z) f p := by
  have hgrowth : ∀ᵐ x ∂Channel.posterior prior s z, ‖f x‖ ≤ B * (1 + channelComplexTiltStatistic prior s z x) :=
    Filter.Eventually.of_forall (fun x => (hfb x).trans (by
      have hΘ := eulerTiltStatistic_nonneg (z - Channel.posteriorMean prior s z)
        (Channel.posteriorFluctuation prior s z x)
      unfold channelComplexTiltStatistic
      nlinarith))
  have hraw := (hasFDerivAt_eulerTiltWeightedIntegral_of_growth (z - Channel.posteriorMean prior s z)
    (measurable_channelComplexTilt_signal prior s z) hf.aestronglyMeasurable hK hc hB hgrowth hexp hp).1
  have h := eulerTiltNormalizedMoment_eq_integral (z - Channel.posteriorMean prior s z) f p hraw
  exact ⟨h.1, h.2.symm⟩

/-- The actual bounded-observable integral has a genuine joint complex derivative. -/
theorem hasFDerivAt_channelComplexTiltExpectation (s : ℝ) (z : EuclideanSpace ℝ ι)
    (f : EuclideanSpace ℝ ι → ℂ) (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B) (hfb : ∀ x, ‖f x‖ ≤ B)
    {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * channelComplexTiltStatistic prior s z x))
      (Channel.posterior prior s z))
    (hmoment : (∫ x, Real.exp (c * channelComplexTiltStatistic prior s z x)
      ∂Channel.posterior prior s z) ≤ Real.exp K)
    {p : EulerTiltParameter ι} (hp : p ∈ eulerTiltWorkingDomain K c) :
    HasFDerivAt (channelComplexTiltExpectation prior s z f)
      (fderiv ℂ (channelComplexTiltExpectation prior s z f) p) p := by
  have hgrowth : ∀ᵐ x ∂Channel.posterior prior s z, ‖f x‖ ≤ B * (1 + channelComplexTiltStatistic prior s z x) :=
    Filter.Eventually.of_forall (fun x => (hfb x).trans (by
      have hΘ := eulerTiltStatistic_nonneg (z - Channel.posteriorMean prior s z)
        (Channel.posteriorFluctuation prior s z x)
      unfold channelComplexTiltStatistic
      nlinarith))
  have hN := (hasFDerivAt_eulerTiltNormalizedMoment (z - Channel.posteriorMean prior s z)
    (measurable_channelComplexTilt_signal prior s z) hf.aestronglyMeasurable hK hc hB hgrowth hexp hmoment hp).2
  have heq : channelComplexTiltExpectation prior s z f =ᶠ[nhds p]
      eulerTiltNormalizedMoment (Channel.posterior prior s z) (Channel.posteriorFluctuation prior s z)
        (z - Channel.posteriorMean prior s z) f := by
    filter_upwards [(isOpen_eulerTiltWorkingDomain K c).mem_nhds hp] with q hq
    exact (channelComplexTiltExpectation_eq_normalizedMoment prior s z f hf hB hfb hK hc hexp hq).2
  exact (hN.congr_of_eventuallyEq heq).differentiableAt.hasFDerivAt

/-- Scalar analytic restrictions for every fixed bounded measurable observable. -/
theorem analyticOnNhd_channelComplexTiltExpectation_path (s : ℝ) (z : EuclideanSpace ℝ ι)
    (f : EuclideanSpace ℝ ι → ℂ) (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B) (hfb : ∀ x, ‖f x‖ ≤ B)
    {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * channelComplexTiltStatistic prior s z x))
      (Channel.posterior prior s z))
    (hmoment : (∫ x, Real.exp (c * channelComplexTiltStatistic prior s z x)
      ∂Channel.posterior prior s z) ≤ Real.exp K)
    {g : ℂ → EulerTiltParameter ι} {a : Set ℂ} (ha : IsOpen a)
    (hg : DifferentiableOn ℂ g a) (hmap : Set.MapsTo g a (eulerTiltWorkingDomain K c)) :
    AnalyticOnNhd ℂ (fun θ => channelComplexTiltExpectation prior s z f (g θ)) a := by
  have hm : DifferentiableOn ℂ (channelComplexTiltExpectation prior s z f) (eulerTiltWorkingDomain K c) := by
    intro p hp
    exact (hasFDerivAt_channelComplexTiltExpectation prior s z f hf hB hfb hK hc hexp hmoment hp).differentiableAt.differentiableWithinAt
  exact (hm.comp hg hmap).analyticOnNhd ha

/-- The concrete normalized density is measurable at every fixed complex parameter. -/
theorem measurable_channelComplexTiltDensity (s : ℝ) (z : EuclideanSpace ℝ ι) (p : EulerTiltParameter ι) :
    Measurable (channelComplexTiltDensity prior s z p) := by
  unfold channelComplexTiltDensity normalizedDensity channelComplexTiltExponent
  exact ((Complex.continuous_exp.comp (continuous_eulerTiltExponent_signal p
    (z - Channel.posteriorMean prior s z))).measurable.comp
      (measurable_channelComplexTilt_signal prior s z)).div_const _

/-- Bounded-observable real restrictions are genuine expectations of the actual later posterior. -/
theorem channelComplexTiltExpectation_real (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι)
    (f : EuclideanSpace ℝ ι → ℂ) (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B) (hfb : ∀ x, ‖f x‖ ≤ B) :
    Integrable f (Channel.posterior prior (s + τ) (channelEulerPoint prior s τ z Δ)) ∧
    Integrable (fun x => channelComplexTiltDensity prior s z (channelComplexRealParameter τ Δ) x * f x)
      (Channel.posterior prior s z) ∧
    channelComplexTiltExpectation prior s z f (channelComplexRealParameter τ Δ) =
      ∫ x, f x ∂Channel.posterior prior (s + τ) (channelEulerPoint prior s τ z Δ) := by
  have hfi : Integrable f (Channel.posterior prior (s + τ) (channelEulerPoint prior s τ z Δ)) := by
    apply (integrable_const B).mono hf.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hB] using hfb x)
  have hm := measurable_channelComplexTiltDensity prior s z (channelComplexRealParameter τ Δ)
  have hiH := (channelComplexTiltDensity_real_control prior s τ z Δ).1
  have hweighted : Integrable (fun x => channelComplexTiltDensity prior s z (channelComplexRealParameter τ Δ) x * f x)
      (Channel.posterior prior s z) := by
    apply (hiH.norm.const_mul B).mono' (hm.mul hf).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x => by
      change ‖channelComplexTiltDensity prior s z (channelComplexRealParameter τ Δ) x * f x‖ ≤ _
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hfb x) (norm_nonneg _)).trans_eq (by ring))
  let w := fun x => (channelComplexTiltDensity prior s z (channelComplexRealParameter τ Δ) x).re
  have hwm : Measurable w := Complex.measurable_re.comp hm
  have hwnonneg : ∀ᵐ x ∂Channel.posterior prior s z, 0 ≤ w x :=
    Filter.Eventually.of_forall (fun x => by
      dsimp [w]
      rw [channelComplexTiltDensity_real]
      exact div_nonneg (Real.exp_nonneg _) (channelEuler_partition_pos prior s τ z Δ).le)
  have htransport := integral_positiveWeightMeasure_eq_weighted w f hwm hwnonneg
  refine ⟨hfi, hweighted, ?_⟩
  rw [posterior_channelComplexTiltDensity_real, htransport]
  unfold channelComplexTiltExpectation
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    dsimp [w]
    rw [channelComplexTiltDensity_real]
    rfl)

end SqrtDiffusion.Posterior
