import SqrtDiffusion.Posterior.ChannelComplexTiltMean
import SqrtDiffusion.Posterior.ChannelEulerCovariance
import SqrtDiffusion.Posterior.EulerTiltCovariance

/-! Bilinear complex covariance continuation of the actual channel posterior. -/

noncomputable section
open MeasureTheory
open scoped BigOperators RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The actual normalized coordinate second moment, with bilinear real coordinate products. -/
def channelComplexTiltRawSecondMoment (s : ℝ) (z : EuclideanSpace ℝ ι)
    (p : EulerTiltParameter ι) (i j : ι) : ℂ :=
  eulerTiltNormalizedMoment (Channel.posterior prior s z) (Channel.posteriorFluctuation prior s z)
    (z - Channel.posteriorMean prior s z)
    (fun x => ((Channel.posteriorFluctuation prior s z x i *
      Channel.posteriorFluctuation prior s z x j : ℝ) : ℂ)) p

/-- The covariance extension is bilinear: there is no complex conjugation of the mean. -/
def channelComplexTiltCovariance (s : ℝ) (z : EuclideanSpace ℝ ι)
    (p : EulerTiltParameter ι) (i j : ι) : ℂ :=
  (Complex.exp p.1) ^ 2 * (channelComplexTiltRawSecondMoment prior s z p i j -
    channelComplexTiltCenteredMean prior s z p i * channelComplexTiltCenteredMean prior s z p j)

/-- The real restriction has the genuine real coordinate second moment and positive real partition. -/
theorem channelComplexTiltRawSecondMoment_real (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) (i j : ι) :
    channelComplexTiltRawSecondMoment prior s z (channelComplexRealParameter τ Δ) i j =
      Complex.ofReal ((∫ x, Real.exp (channelEulerTiltExponent prior s τ z Δ x) *
        (Channel.posteriorFluctuation prior s z x i * Channel.posteriorFluctuation prior s z x j)
        ∂Channel.posterior prior s z) /
        (∫ x, Real.exp (channelEulerTiltExponent prior s τ z Δ x) ∂Channel.posterior prior s z)) := by
  have hi : Integrable (fun x => Real.exp (channelEulerTiltExponent prior s τ z Δ x) *
      (Channel.posteriorFluctuation prior s z x i * Channel.posteriorFluctuation prior s z x j))
      (Channel.posterior prior s z) := by
    simpa only [EuclideanSpace.basisFun_inner] using
      integrable_channelEuler_weighted_inner_mul prior s τ z Δ
        (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ j)
  have heq (x : EuclideanSpace ℝ ι) :
      Complex.exp (channelComplexTiltExponent prior s z (channelComplexRealParameter τ Δ) x) *
        ((Channel.posteriorFluctuation prior s z x i * Channel.posteriorFluctuation prior s z x j : ℝ) : ℂ) =
      Complex.ofReal (Real.exp (channelEulerTiltExponent prior s τ z Δ x) *
        (Channel.posteriorFluctuation prior s z x i * Channel.posteriorFluctuation prior s z x j)) := by
    rw [channelComplexTiltExponent_real, ← Complex.ofReal_exp]
    simp only [Complex.ofReal_mul]
  unfold channelComplexTiltRawSecondMoment eulerTiltNormalizedMoment eulerTiltWeightedIntegral
  change (channelComplexTiltPartition prior s z (channelComplexRealParameter τ Δ))⁻¹ *
    (∫ x, Complex.exp (channelComplexTiltExponent prior s z (channelComplexRealParameter τ Δ) x) *
      ((Channel.posteriorFluctuation prior s z x i * Channel.posteriorFluctuation prior s z x j : ℝ) : ℂ)
      ∂Channel.posterior prior s z) = _
  simp_rw [heq]
  rw [channelComplexTiltPartition_real, integral_complex_ofReal, Complex.ofReal_div]
  ring

/-- Every real covariance entry is exactly the cast of the actual later channel covariance. -/
theorem channelComplexTiltCovariance_real (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) (i j : ι) :
    channelComplexTiltCovariance prior s z (channelComplexRealParameter τ Δ) i j =
      Complex.ofReal (channelCovarianceMatrix prior (s + τ) (channelEulerPoint prior s τ z Δ) i j) := by
  unfold channelCovarianceMatrix
  rw [posteriorCovariance_channelEuler]
  simp only [EuclideanSpace.basisFun_inner]
  unfold channelComplexTiltCovariance
  rw [channelComplexTiltRawSecondMoment_real, channelComplexTiltCenteredMean_real]
  simp [channelComplexRealParameter, realEuclideanComplexification, Complex.ofReal_exp,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]

/-- Raw weighted coordinate products have genuine integrals on the full closed working radii. -/
theorem integrable_channelComplexTilt_raw_coordinate_product (s : ℝ) (z : EuclideanSpace ℝ ι)
    {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c) {p : EulerTiltParameter ι}
    (hτ : ‖p.1‖ ≤ eulerTiltCommonRadius c / K)
    (hΔ : ‖p.2‖ ≤ eulerTiltCommonRadius c / Real.sqrt K)
    (hexp : Integrable (fun x => Real.exp (c * channelComplexTiltStatistic prior s z x))
      (Channel.posterior prior s z)) (i j : ι) :
    Integrable (fun x => Complex.exp (channelComplexTiltExponent prior s z p x) *
      ((Channel.posteriorFluctuation prior s z x i * Channel.posteriorFluctuation prior s z x j : ℝ) : ℂ))
      (Channel.posterior prior s z) := by
  have : ENNReal.HolderTriple (4 : ENNReal) 4 2 := by
    constructor
    apply (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp
    rw [ENNReal.toReal_add (by simp) (by simp)]
    norm_num [ENNReal.toReal_inv]
  have hU4 := Channel.memLp_posteriorFluctuation prior s z 4
  have hprod : MemLp (fun x => Channel.posteriorFluctuation prior s z x i *
      Channel.posteriorFluctuation prior s z x j) 2 (Channel.posterior prior s z) := by
    have h := (hU4.const_inner (𝕜 := ℝ) (EuclideanSpace.basisFun ι ℝ i)).fun_mul (r := 2)
      (hU4.const_inner (𝕜 := ℝ) (EuclideanSpace.basisFun ι ℝ j))
    simpa only [EuclideanSpace.basisFun_inner] using h
  have hm : Measurable (fun x => ((Channel.posteriorFluctuation prior s z x i *
      Channel.posteriorFluctuation prior s z x j : ℝ) : ℂ)) := by unfold Channel.posteriorFluctuation; fun_prop
  have hVc : MemLp (fun x => ((Channel.posteriorFluctuation prior s z x i *
      Channel.posteriorFluctuation prior s z x j : ℝ) : ℂ)) 2 (Channel.posterior prior s z) :=
    hprod.of_le hm.aestronglyMeasurable (Filter.Eventually.of_forall (fun x => by
      rw [Complex.norm_real]))
  have hW := memLp_of_memLp_sub_one (memLp_eulerTiltWeight_sub_one
    (z - Channel.posteriorMean prior s z) (measurable_channelComplexTilt_signal prior s z)
    hK hc hτ hΔ hexp)
  exact hW.integrable_mul hVc

/-- The normalized coordinate moment is an actual integrable density moment, not a default quotient. -/
theorem channelComplexTiltRawSecondMoment_eq_integral (s : ℝ) (z : EuclideanSpace ℝ ι)
    {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c) {p : EulerTiltParameter ι}
    (hτ : ‖p.1‖ ≤ eulerTiltCommonRadius c / K)
    (hΔ : ‖p.2‖ ≤ eulerTiltCommonRadius c / Real.sqrt K)
    (hexp : Integrable (fun x => Real.exp (c * channelComplexTiltStatistic prior s z x))
      (Channel.posterior prior s z)) (i j : ι) :
    Integrable (fun x => channelComplexTiltDensity prior s z p x *
      ((Channel.posteriorFluctuation prior s z x i * Channel.posteriorFluctuation prior s z x j : ℝ) : ℂ))
      (Channel.posterior prior s z) ∧
    channelComplexTiltRawSecondMoment prior s z p i j =
      complexSecondMoment (Channel.posterior prior s z) (channelComplexTiltDensity prior s z p)
        (Channel.posteriorFluctuation prior s z) i j :=
  eulerTiltNormalizedMoment_eq_integral (z - Channel.posteriorMean prior s z)
    (fun x => ((Channel.posteriorFluctuation prior s z x i *
      Channel.posteriorFluctuation prior s z x j : ℝ) : ℂ)) p
    (integrable_channelComplexTilt_raw_coordinate_product prior s z hK hc hτ hΔ hexp i j)

/-- Continuous coordinate projections commute with the genuine normalized vector mean. -/
theorem channelComplexTiltCenteredMean_coordinate (s : ℝ) (z : EuclideanSpace ℝ ι)
    {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c) {p : EulerTiltParameter ι}
    (hτ : ‖p.1‖ ≤ eulerTiltCommonRadius c / K)
    (hΔ : ‖p.2‖ ≤ eulerTiltCommonRadius c / Real.sqrt K)
    (hexp : Integrable (fun x => Real.exp (c * channelComplexTiltStatistic prior s z x))
      (Channel.posterior prior s z)) (i : ι) :
    channelComplexTiltCenteredMean prior s z p i =
      complexWeightedMean (Channel.posterior prior s z) (channelComplexTiltDensity prior s z p)
        (Channel.posteriorFluctuation prior s z) i := by
  obtain ⟨hi, heq⟩ := channelComplexTiltCenteredMean_eq_integral prior s z hK hc hτ hΔ hexp
  rw [heq]
  have h := (EuclideanSpace.proj (𝕜 := ℂ) i).integral_comp_comm hi
  simpa [EuclideanSpace.coe_proj, complexWeightedMean, realEuclideanComplexification] using h.symm

/-- The actual normalized coordinate moment has a genuine joint complex Fréchet derivative. -/
theorem hasFDerivAt_channelComplexTiltRawSecondMoment (s : ℝ) (z : EuclideanSpace ℝ ι)
    {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * channelComplexTiltStatistic prior s z x))
      (Channel.posterior prior s z))
    (hmoment : (∫ x, Real.exp (c * channelComplexTiltStatistic prior s z x)
      ∂Channel.posterior prior s z) ≤ Real.exp K)
    {p : EulerTiltParameter ι} (hp : p ∈ eulerTiltWorkingDomain K c) (i j : ι) :
    HasFDerivAt (fun q => channelComplexTiltRawSecondMoment prior s z q i j)
      (fderiv ℂ (fun q => channelComplexTiltRawSecondMoment prior s z q i j) p) p := by
  have hU := measurable_channelComplexTilt_signal prior s z
  have hm : Measurable (fun x => ((Channel.posteriorFluctuation prior s z x i *
      Channel.posteriorFluctuation prior s z x j : ℝ) : ℂ)) := by unfold Channel.posteriorFluctuation; fun_prop
  have hgrowth : ∀ᵐ x ∂Channel.posterior prior s z,
      ‖((Channel.posteriorFluctuation prior s z x i * Channel.posteriorFluctuation prior s z x j : ℝ) : ℂ)‖ ≤
        1 * (1 + channelComplexTiltStatistic prior s z x) :=
    Filter.Eventually.of_forall (fun x => by
      simpa only [one_mul, channelComplexTiltStatistic, Complex.ofReal_mul] using
        (eulerTilt_coordinate_product_growth (z - Channel.posteriorMean prior s z)
          (Channel.posteriorFluctuation prior s z x) i j))
  exact (hasFDerivAt_eulerTiltNormalizedMoment (z - Channel.posteriorMean prior s z) hU hm.aestronglyMeasurable
    hK hc (by norm_num) hgrowth hexp hmoment hp).2.differentiableAt.hasFDerivAt

/-- Entrywise covariance derivatives are genuine joint complex derivatives of bilinear centered moments. -/
theorem hasFDerivAt_channelComplexTiltCovariance (s : ℝ) (z : EuclideanSpace ℝ ι)
    {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * channelComplexTiltStatistic prior s z x))
      (Channel.posterior prior s z))
    (hmoment : (∫ x, Real.exp (c * channelComplexTiltStatistic prior s z x)
      ∂Channel.posterior prior s z) ≤ Real.exp K)
    {p : EulerTiltParameter ι} (hp : p ∈ eulerTiltWorkingDomain K c) (i j : ι) :
    HasFDerivAt (fun q => channelComplexTiltCovariance prior s z q i j)
      (fderiv ℂ (fun q => channelComplexTiltCovariance prior s z q i j) p) p := by
  have hM := hasFDerivAt_channelComplexTiltRawSecondMoment prior s z hK hc hexp hmoment hp i j
  have hζ := hasFDerivAt_channelComplexTiltCenteredMean prior s z hK hc hexp hmoment hp
  have hζi := (EuclideanSpace.proj (𝕜 := ℂ) i).hasFDerivAt.comp p hζ
  have hζj := (EuclideanSpace.proj (𝕜 := ℂ) j).hasFDerivAt.comp p hζ
  have hE := (Complex.hasDerivAt_exp p.1).comp_hasFDerivAt p
    (ContinuousLinearMap.fst ℂ ℂ (EuclideanSpace ℂ ι)).hasFDerivAt
  exact ((hE.pow 2).mul (hM.sub (hζi.mul hζj))).differentiableAt.hasFDerivAt

/-- The actual covariance entries admit scalar analytic restrictions along every holomorphic path. -/
theorem analyticOnNhd_channelComplexTiltCovariance_path (s : ℝ) (z : EuclideanSpace ℝ ι)
    {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * channelComplexTiltStatistic prior s z x))
      (Channel.posterior prior s z))
    (hmoment : (∫ x, Real.exp (c * channelComplexTiltStatistic prior s z x)
      ∂Channel.posterior prior s z) ≤ Real.exp K)
    {g : ℂ → EulerTiltParameter ι} {a : Set ℂ} (ha : IsOpen a)
    (hg : DifferentiableOn ℂ g a) (hmap : Set.MapsTo g a (eulerTiltWorkingDomain K c)) (i j : ι) :
    AnalyticOnNhd ℂ (fun θ => channelComplexTiltCovariance prior s z (g θ) i j) a := by
  have hm : DifferentiableOn ℂ (fun p => channelComplexTiltCovariance prior s z p i j)
      (eulerTiltWorkingDomain K c) := by
    intro p hp
    exact (hasFDerivAt_channelComplexTiltCovariance prior s z hK hc hexp hmoment hp i j).differentiableAt.differentiableWithinAt
  exact (hm.comp hg hmap).analyticOnNhd ha

/-- The bilinear covariance extension is exactly the actual scaled centered integral, with
integrability and normalization established before the centering identity. -/
theorem channelComplexTiltCovariance_eq_integral (s : ℝ) (z : EuclideanSpace ℝ ι)
    {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c) {p : EulerTiltParameter ι}
    (hτ : ‖p.1‖ ≤ eulerTiltCommonRadius c / K)
    (hΔ : ‖p.2‖ ≤ eulerTiltCommonRadius c / Real.sqrt K)
    (hexp : Integrable (fun x => Real.exp (c * channelComplexTiltStatistic prior s z x))
      (Channel.posterior prior s z))
    (hmoment : (∫ x, Real.exp (c * channelComplexTiltStatistic prior s z x)
      ∂Channel.posterior prior s z) ≤ Real.exp K) (i j : ι) :
    Integrable (fun x => channelComplexTiltDensity prior s z p x *
      (Complex.exp p.1 * (Channel.posteriorFluctuation prior s z x i : ℂ) -
        Complex.exp p.1 * channelComplexTiltCenteredMean prior s z p i) *
      (Complex.exp p.1 * (Channel.posteriorFluctuation prior s z x j : ℂ) -
        Complex.exp p.1 * channelComplexTiltCenteredMean prior s z p j)) (Channel.posterior prior s z) ∧
    channelComplexTiltCovariance prior s z p i j =
      ∫ x, channelComplexTiltDensity prior s z p x *
        (Complex.exp p.1 * (Channel.posteriorFluctuation prior s z x i : ℂ) -
          Complex.exp p.1 * channelComplexTiltCenteredMean prior s z p i) *
        (Complex.exp p.1 * (Channel.posteriorFluctuation prior s z x j : ℂ) -
          Complex.exp p.1 * channelComplexTiltCenteredMean prior s z p j) ∂Channel.posterior prior s z := by
  let μ := Channel.posterior prior s z
  let U := Channel.posteriorFluctuation prior s z
  let H := channelComplexTiltDensity prior s z p
  let ζ := complexWeightedMean μ H U
  have hcH := channelComplexTilt_control prior s z hK hc hτ hΔ hexp hmoment
  have hiH : Integrable H μ := hcH.2.2.2.1
  have hmass : (∫ x, H x ∂μ) = 1 := hcH.2.2.2.2
  have hiV := (channelComplexTiltCenteredMean_eq_integral prior s z hK hc hτ hΔ hexp).1
  have hfirst (k : ι) : Integrable (fun x => H x * (U x k : ℂ)) μ := by
    have h := (EuclideanSpace.proj (𝕜 := ℂ) k).integrable_comp hiV
    simpa [EuclideanSpace.coe_proj, realEuclideanComplexification, H, U, μ] using h
  have hsecond (k l : ι) : Integrable (fun x => H x * ((U x k * U x l : ℝ) : ℂ)) μ :=
    (channelComplexTiltRawSecondMoment_eq_integral prior s z hK hc hτ hΔ hexp k l).1
  have hmean (k : ι) : channelComplexTiltCenteredMean prior s z p k = ζ k :=
    channelComplexTiltCenteredMean_coordinate prior s z hK hc hτ hΔ hexp k
  have hcenterInt : Integrable (fun x => H x * ((U x i : ℂ) - ζ i) * ((U x j : ℂ) - ζ j)) μ := by
    have h := (((hsecond i j).sub ((hfirst j).const_mul (ζ i))).sub
      ((hfirst i).const_mul (ζ j))).add (hiH.const_mul (ζ i * ζ j))
    apply h.congr
    exact Filter.Eventually.of_forall (fun x => by
      simp only [Pi.add_apply, Pi.sub_apply, Complex.ofReal_mul]
      ring)
  have hscaledInt : Integrable (fun x => H x *
      (Complex.exp p.1 * (U x i : ℂ) - Complex.exp p.1 * ζ i) *
      (Complex.exp p.1 * (U x j : ℂ) - Complex.exp p.1 * ζ j)) μ := by
    apply (hcenterInt.const_mul ((Complex.exp p.1) ^ 2)).congr
    exact Filter.Eventually.of_forall (fun x => by ring)
  have hcenter : channelComplexTiltCovariance prior s z p i j =
      (Complex.exp p.1) ^ 2 * complexCenteredSecondMoment μ H U i j := by
    unfold channelComplexTiltCovariance
    rw [(channelComplexTiltRawSecondMoment_eq_integral prior s z hK hc hτ hΔ hexp i j).2,
      hmean i, hmean j]
    rw [complexCenteredSecondMoment_eq_sub_rank_one H U hiH hfirst hsecond hmass i j]
  rw [hmean i, hmean j]
  exact ⟨hscaledInt, hcenter.trans (integral_scaled_complex_centered_secondMoment
    (Complex.exp p.1) H U i j).symm⟩

/-- The actual scaled covariance continuation has dimension-free Frobenius bound 270K/c. -/
theorem complexFrobeniusNorm_channelComplexTiltCovariance_le (s : ℝ) (z : EuclideanSpace ℝ ι)
    {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c) {p : EulerTiltParameter ι}
    (hτ : ‖p.1‖ ≤ eulerTiltCommonRadius c / K)
    (hΔ : ‖p.2‖ ≤ eulerTiltCommonRadius c / Real.sqrt K)
    (hexp : Integrable (fun x => Real.exp (c * channelComplexTiltStatistic prior s z x))
      (Channel.posterior prior s z))
    (hmoment : (∫ x, Real.exp (c * channelComplexTiltStatistic prior s z x)
      ∂Channel.posterior prior s z) ≤ Real.exp K) :
    complexFrobeniusNorm (channelComplexTiltCovariance prior s z p) ≤ 270 * K / c := by
  have heq : channelComplexTiltCovariance prior s z p = fun i j => ∫ x,
      channelComplexTiltDensity prior s z p x *
        (Complex.exp p.1 * (Channel.posteriorFluctuation prior s z x i : ℂ) -
          Complex.exp p.1 * complexWeightedMean (Channel.posterior prior s z)
            (channelComplexTiltDensity prior s z p) (Channel.posteriorFluctuation prior s z) i) *
        (Complex.exp p.1 * (Channel.posteriorFluctuation prior s z x j : ℂ) -
          Complex.exp p.1 * complexWeightedMean (Channel.posterior prior s z)
            (channelComplexTiltDensity prior s z p) (Channel.posteriorFluctuation prior s z) j)
        ∂Channel.posterior prior s z := by
    funext i j
    rw [(channelComplexTiltCovariance_eq_integral prior s z hK hc hτ hΔ hexp hmoment i j).2,
      channelComplexTiltCenteredMean_coordinate prior s z hK hc hτ hΔ hexp i,
      channelComplexTiltCenteredMean_coordinate prior s z hK hc hτ hΔ hexp j]
  rw [heq]
  exact complex_covariance_scaled_normalized_eulerTilt_le (z - Channel.posteriorMean prior s z)
    (measurable_channelComplexTilt_signal prior s z) hK hc hτ hΔ hexp hmoment

end SqrtDiffusion.Posterior
