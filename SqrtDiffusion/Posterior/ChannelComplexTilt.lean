import SqrtDiffusion.Posterior.ChannelEulerTilt
import SqrtDiffusion.Posterior.EulerTiltAnalyticPaths
import SqrtDiffusion.Posterior.PositiveSecondMoment

/-! Actual Gaussian-posterior base substitution and real restrictions of the complex Euler tilt. -/

noncomputable section
open MeasureTheory
open scoped BigOperators RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The existing complex Euler exponent applied to the actual centered channel posterior. -/
def channelComplexTiltExponent (s : ℝ) (z : EuclideanSpace ℝ ι)
    (p : EulerTiltParameter ι) (x : EuclideanSpace ℝ ι) : ℂ :=
  eulerTiltExponent p.1 p.2 (z - Channel.posteriorMean prior s z)
    (Channel.posteriorFluctuation prior s z x)

/-- The actual complex partition under the existing posterior measure. -/
def channelComplexTiltPartition (s : ℝ) (z : EuclideanSpace ℝ ι) (p : EulerTiltParameter ι) : ℂ :=
  ∫ x, Complex.exp (channelComplexTiltExponent prior s z p x) ∂Channel.posterior prior s z

/-- A complex normalized density relative to the existing posterior, not a second posterior kernel. -/
def channelComplexTiltDensity (s : ℝ) (z : EuclideanSpace ℝ ι)
    (p : EulerTiltParameter ι) (x : EuclideanSpace ℝ ι) : ℂ :=
  normalizedDensity (Channel.posterior prior s z)
    (fun y => Complex.exp (channelComplexTiltExponent prior s z p y)) x

/-- The canonical real parameter restriction. -/
def channelComplexRealParameter (τ : ℝ) (Δ : EuclideanSpace ℝ ι) : EulerTiltParameter ι :=
  (τ, realEuclideanComplexification Δ)

/-- The concrete real signal is Borel measurable without a prior moment hypothesis. -/
theorem measurable_channelComplexTilt_signal (s : ℝ) (z : EuclideanSpace ℝ ι) :
    Measurable (Channel.posteriorFluctuation prior s z) := by
  unfold Channel.posteriorFluctuation
  fun_prop

/-- The concrete signal has a genuine zero Bochner mean under the base posterior. -/
theorem integral_channelComplexTilt_signal (s : ℝ) (z : EuclideanSpace ℝ ι) :
    (∫ x, Channel.posteriorFluctuation prior s z x ∂Channel.posterior prior s z) = 0 :=
  Channel.integral_posteriorFluctuation prior s z

/-- The concrete signal is genuinely integrable, including for priors without a second moment. -/
theorem integrable_channelComplexTilt_signal (s : ℝ) (z : EuclideanSpace ℝ ι) :
    Integrable (Channel.posteriorFluctuation prior s z) (Channel.posterior prior s z) :=
  (Channel.memLp_posteriorFluctuation prior s z 2).integrable (by norm_num)

/-- The complex exponent restricts exactly to the genuine real channel exponent. -/
theorem channelComplexTiltExponent_real (s τ : ℝ) (z Δ x : EuclideanSpace ℝ ι) :
    channelComplexTiltExponent prior s z (channelComplexRealParameter τ Δ) x =
      (channelEulerTiltExponent prior s τ z Δ x : ℂ) := by
  simp only [channelComplexTiltExponent, channelComplexRealParameter, channelEulerTiltExponent,
    eulerTiltExponent, channelEulerExponent, complexBilinearRealDot_complexification,
    ← Complex.ofReal_exp, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

/-- The real restriction has a genuine complex likelihood integral. -/
theorem integrable_channelComplexTiltWeight_real (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) :
    Integrable (fun x => Complex.exp (channelComplexTiltExponent prior s z
      (channelComplexRealParameter τ Δ) x)) (Channel.posterior prior s z) := by
  have h := (@RCLike.ofRealLI ℂ _).toContinuousLinearMap.integrable_comp
    (integrable_exp_channelEulerTiltExponent prior s τ z Δ)
  (convert h using 1; try rfl)
  funext x
  rw [channelComplexTiltExponent_real, ← Complex.ofReal_exp]
  rfl

/-- The real restriction of the partition is the complexification of the genuine positive partition. -/
theorem channelComplexTiltPartition_real (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) :
    channelComplexTiltPartition prior s z (channelComplexRealParameter τ Δ) =
      Complex.ofReal (∫ x, Real.exp (channelEulerTiltExponent prior s τ z Δ x)
        ∂Channel.posterior prior s z) := by
  simp only [channelComplexTiltPartition, channelComplexTiltExponent_real,
    ← Complex.ofReal_exp, integral_complex_ofReal]

/-- The actual positive real partition excludes complex cancellation on the real restriction. -/
theorem channelComplexTiltPartition_real_ne_zero (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) :
    channelComplexTiltPartition prior s z (channelComplexRealParameter τ Δ) ≠ 0 := by
  rw [channelComplexTiltPartition_real, Complex.ofReal_ne_zero]
  exact (channelEuler_partition_pos prior s τ z Δ).ne'

/-- The real density restriction is exactly the actual normalized real likelihood. -/
theorem channelComplexTiltDensity_real (s τ : ℝ) (z Δ x : EuclideanSpace ℝ ι) :
    channelComplexTiltDensity prior s z (channelComplexRealParameter τ Δ) x =
      Complex.ofReal (Real.exp (channelEulerTiltExponent prior s τ z Δ x) /
        ∫ y, Real.exp (channelEulerTiltExponent prior s τ z Δ y)
          ∂Channel.posterior prior s z) := by
  simp only [channelComplexTiltDensity, normalizedDensity, partition,
    channelComplexTiltExponent_real, ← Complex.ofReal_exp, integral_complex_ofReal,
    Complex.ofReal_div]

/-- The real density restriction constructs the actual later posterior law. -/
theorem posterior_channelComplexTiltDensity_real (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) :
    Channel.posterior prior (s + τ) (channelEulerPoint prior s τ z Δ) =
      positiveWeightMeasure (Channel.posterior prior s z)
        (fun x => (channelComplexTiltDensity prior s z (channelComplexRealParameter τ Δ) x).re) := by
  rw [posterior_channelEuler_eq_withDensity]
  unfold positiveWeightMeasure
  congr 1
  funext x
  change ENNReal.ofReal _ = ENNReal.ofReal
    ((channelComplexTiltDensity prior s z (channelComplexRealParameter τ Δ) x).re)
  rw [channelComplexTiltDensity_real]
  rfl

/-- The full source statistic evaluated under the actual base posterior. -/
def channelComplexTiltStatistic (s : ℝ) (z x : EuclideanSpace ℝ ι) : ℝ :=
  eulerTiltStatistic (z - Channel.posteriorMean prior s z)
    (Channel.posteriorFluctuation prior s z x)

/-- Genuine real-restriction density integrability and normalization accompany the restriction identity. -/
theorem channelComplexTiltDensity_real_control (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) :
    Integrable (channelComplexTiltDensity prior s z (channelComplexRealParameter τ Δ))
      (Channel.posterior prior s z) ∧
    (∫ x, channelComplexTiltDensity prior s z (channelComplexRealParameter τ Δ) x
      ∂Channel.posterior prior s z) = 1 := by
  have hi := integrable_channelComplexTiltWeight_real prior s τ z Δ
  have hn := channelComplexTiltPartition_real_ne_zero prior s τ z Δ
  exact ⟨integrable_normalizedDensity hi, integral_normalizedDensity hn⟩

/-- Actual partition and normalized density control on the full closed working radii. -/
theorem channelComplexTilt_control (s : ℝ) (z : EuclideanSpace ℝ ι)
    {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c) {p : EulerTiltParameter ι}
    (hτ : ‖p.1‖ ≤ eulerTiltCommonRadius c / K)
    (hΔ : ‖p.2‖ ≤ eulerTiltCommonRadius c / Real.sqrt K)
    (hexp : Integrable (fun x => Real.exp (c * channelComplexTiltStatistic prior s z x))
      (Channel.posterior prior s z))
    (hmoment : (∫ x, Real.exp (c * channelComplexTiltStatistic prior s z x)
      ∂Channel.posterior prior s z) ≤ Real.exp K) :
    Integrable (fun x => Complex.exp (channelComplexTiltExponent prior s z p x))
      (Channel.posterior prior s z) ∧
    1 / 2 ≤ ‖channelComplexTiltPartition prior s z p‖ ∧
    channelComplexTiltPartition prior s z p ≠ 0 ∧
    Integrable (channelComplexTiltDensity prior s z p) (Channel.posterior prior s z) ∧
    (∫ x, channelComplexTiltDensity prior s z p x ∂Channel.posterior prior s z) = 1 := by
  obtain ⟨hi, hh, hn, hmass⟩ := eulerTilt_partition_control (z - Channel.posteriorMean prior s z)
    (measurable_channelComplexTilt_signal prior s z) hK hc hτ hΔ hexp hmoment
  exact ⟨hi, hh, hn, integrable_normalizedDensity hi, hmass⟩

/-- The concrete actual partition has a genuine joint complex Fréchet derivative. -/
theorem hasFDerivAt_channelComplexTiltPartition (s : ℝ) (z : EuclideanSpace ℝ ι)
    {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * channelComplexTiltStatistic prior s z x))
      (Channel.posterior prior s z))
    {p : EulerTiltParameter ι} (hp : p ∈ eulerTiltWorkingDomain K c) :
    Integrable (fun x => eulerTiltWeightFDeriv p (z - Channel.posteriorMean prior s z)
      (Channel.posteriorFluctuation prior s z x)) (Channel.posterior prior s z) ∧
    HasFDerivAt (channelComplexTiltPartition prior s z)
      (∫ x, eulerTiltWeightFDeriv p (z - Channel.posteriorMean prior s z)
        (Channel.posteriorFluctuation prior s z x) ∂Channel.posterior prior s z) p :=
  hasFDerivAt_eulerTiltPartitionIntegral (z - Channel.posteriorMean prior s z)
    (measurable_channelComplexTilt_signal prior s z) hK hc hexp hp

/-- Pointwise normalized channel densities are scalar analytic along actual holomorphic parameter paths. -/
theorem analyticOnNhd_channelComplexTiltDensity_path (s : ℝ) (z : EuclideanSpace ℝ ι)
    {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * channelComplexTiltStatistic prior s z x))
      (Channel.posterior prior s z))
    (hmoment : (∫ x, Real.exp (c * channelComplexTiltStatistic prior s z x)
      ∂Channel.posterior prior s z) ≤ Real.exp K)
    {g : ℂ → EulerTiltParameter ι} {a : Set ℂ} (ha : IsOpen a)
    (hg : DifferentiableOn ℂ g a) (hmap : Set.MapsTo g a (eulerTiltWorkingDomain K c))
    (x : EuclideanSpace ℝ ι) :
    AnalyticOnNhd ℂ (fun θ => channelComplexTiltDensity prior s z (g θ) x) a :=
  analyticOnNhd_eulerTiltNormalizedDensity_path (z - Channel.posteriorMean prior s z)
    (measurable_channelComplexTilt_signal prior s z) hK hc hexp hmoment ha hg hmap x

end SqrtDiffusion.Posterior
