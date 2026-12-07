import SqrtDiffusion.Posterior.ChannelComplexTilt
import SqrtDiffusion.Posterior.ChannelPosteriorKL
import SqrtDiffusion.Posterior.RealTiltRawPartition
import SqrtDiffusion.Posterior.HullInterpolation

/-! # Actual centered channel exponents and their real Jeffreys restriction

The sufficient statistic remains the fixed variable `exp(s)*X0`.
Polynomial integrability is derived before centering. Normalized-density
identities alone are not used as convergence certificates.
-/
noncomputable section
open MeasureTheory InformationTheory
open scoped BigOperators RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def channelCenteredTiltExponent (s : ℝ) (z : EuclideanSpace ℝ ι)
    (p : EulerTiltParameter ι) (y : EuclideanSpace ℝ ι) : ℂ :=
  channelComplexTiltExponent prior s z p y -
    ∫ w, channelComplexTiltExponent prior s z p w ∂Channel.posterior prior s z

def channelComplexCenteredJeffreys (s : ℝ) (z : EuclideanSpace ℝ ι)
    (p : EulerTiltParameter ι) : ℂ :=
  ∫ y, channelComplexTiltDensity prior s z p y *
    channelCenteredTiltExponent prior s z p y ∂Channel.posterior prior s z

theorem integrable_channelComplexTiltExponent_posterior
    (s t : ℝ) (z w : EuclideanSpace ℝ ι) (p : EulerTiltParameter ι) :
    Integrable (channelComplexTiltExponent prior s z p) (Channel.posterior prior t w) := by
  have hU : MemLp (Channel.posteriorFluctuation prior s z) 2 (Channel.posterior prior t w) :=
    ((Channel.memLp_posterior_nat prior t w 2).const_smul (Real.exp s)).sub (memLp_const _)
  have hi := hU.integrable (by norm_num)
  have hinner := (@RCLike.ofRealLI ℂ _).toContinuousLinearMap.integrable_comp
    (hi.const_inner (z - Channel.posteriorMean prior s z))
  have hsq := (@RCLike.ofRealLI ℂ _).toContinuousLinearMap.integrable_comp hU.integrable_norm_pow'
  have hdot : Integrable (fun y => complexBilinearRealDot p.2
      (Channel.posteriorFluctuation prior s z y)) (Channel.posterior prior t w) := by
    apply integrable_finsetSum
    intro i _
    have hcoord := hi.const_inner (𝕜 := ℝ) (EuclideanSpace.basisFun ι ℝ i)
    simp only [EuclideanSpace.basisFun_inner] at hcoord
    exact ((@RCLike.ofRealLI ℂ _).toContinuousLinearMap.integrable_comp hcoord).const_mul _
  exact ((hinner.const_mul _).add (hdot.const_mul _)).sub (hsq.const_mul _)

theorem integrable_channelCenteredTiltExponent_posterior
    (s t : ℝ) (z w : EuclideanSpace ℝ ι) (p : EulerTiltParameter ι) :
    Integrable (channelCenteredTiltExponent prior s z p) (Channel.posterior prior t w) :=
  (integrable_channelComplexTiltExponent_posterior prior s t z w p).sub (integrable_const _)

theorem integral_channelCenteredTiltExponent
    (s : ℝ) (z : EuclideanSpace ℝ ι) (p : EulerTiltParameter ι) :
    (∫ y, channelCenteredTiltExponent prior s z p y ∂Channel.posterior prior s z) = 0 := by
  unfold channelCenteredTiltExponent
  rw [
    integral_sub (integrable_channelComplexTiltExponent_posterior prior s s z z p) (integrable_const _)]
  simp

theorem integral_channelComplexTiltExponent (s : ℝ) (z : EuclideanSpace ℝ ι)
    (p : EulerTiltParameter ι) :
    (∫ y, channelComplexTiltExponent prior s z p y ∂Channel.posterior prior s z) =
      -((Complex.exp p.1)^2 - 1)/2 *
        (Channel.operatorTrace (Channel.posteriorCovariance prior s z) : ℂ) := by
  have hU := Channel.memLp_posteriorFluctuation prior s z 2
  have hi := hU.integrable (by norm_num)
  have hinner : Integrable (fun y => (⟪z-Channel.posteriorMean prior s z,
      Channel.posteriorFluctuation prior s z y⟫ : ℂ)) (Channel.posterior prior s z) :=
    (@RCLike.ofRealLI ℂ _).toContinuousLinearMap.integrable_comp
      (hi.const_inner (𝕜 := ℝ) (z - Channel.posteriorMean prior s z))
  have hsReal : Integrable (fun y => ‖Channel.posteriorFluctuation prior s z y‖^2)
      (Channel.posterior prior s z) := hU.integrable_norm_pow (by norm_num : (2:ℕ)≠0)
  have hsq : Integrable (fun y => ((‖Channel.posteriorFluctuation prior s z y‖^2 : ℝ) : ℂ))
      (Channel.posterior prior s z) :=
    (@RCLike.ofRealLI ℂ _).toContinuousLinearMap.integrable_comp hsReal
  let L : EuclideanSpace ℝ ι →L[ℝ] ℂ :=
    ((innerSL ℂ (conjugateEuclideanVector p.2)).restrictScalars ℝ).comp
      realEuclideanComplexification.toContinuousLinearMap
  have hL (y : EuclideanSpace ℝ ι) :
      L (Channel.posteriorFluctuation prior s z y) =
        complexBilinearRealDot p.2 (Channel.posteriorFluctuation prior s z y) := by
    exact (complexBilinearRealDot_eq_inner _ _).symm
  have hdot : Integrable (fun y => complexBilinearRealDot p.2
      (Channel.posteriorFluctuation prior s z y)) (Channel.posterior prior s z) := by
    simpa only [hL] using L.integrable_comp hi
  have hd : (∫ y, complexBilinearRealDot p.2 (Channel.posteriorFluctuation prior s z y)
      ∂Channel.posterior prior s z) = 0 := by
    simpa only [hL, Channel.integral_posteriorFluctuation, map_zero] using
      L.integral_comp_comm hi
  unfold channelComplexTiltExponent eulerTiltExponent
  rw [integral_sub
      (f := fun y => (Complex.exp p.1-1)*(⟪z-Channel.posteriorMean prior s z, Channel.posteriorFluctuation prior s z y⟫ : ℂ) +
        Complex.exp p.1*complexBilinearRealDot p.2 (Channel.posteriorFluctuation prior s z y))
      (g := fun y => ((Complex.exp p.1)^2-1)/2*((‖Channel.posteriorFluctuation prior s z y‖^2 : ℝ) : ℂ))
      ((hinner.const_mul (Complex.exp p.1-1)).add (hdot.const_mul (Complex.exp p.1)))
      (hsq.const_mul (((Complex.exp p.1)^2-1)/2)),
    integral_add (hinner.const_mul (Complex.exp p.1-1)) (hdot.const_mul (Complex.exp p.1)), integral_const_mul,
    integral_const_mul, integral_const_mul, hd, integral_complex_ofReal,
    integral_inner hi, Channel.integral_posteriorFluctuation]
  simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, add_zero, zero_sub,
    integral_complex_ofReal, Channel.integral_posteriorFluctuation_norm_sq]
  ring

theorem channelCenteredTiltExponent_eq_bilinear
    (s : ℝ) (z y : EuclideanSpace ℝ ι) (p : EulerTiltParameter ι) :
    channelCenteredTiltExponent prior s z p y =
      complexBilinearRealDot
        ((Complex.exp p.1-1) • realEuclideanComplexification (z-Channel.posteriorMean prior s z) +
          Complex.exp p.1 • p.2) (Channel.posteriorFluctuation prior s z y) -
      ((Complex.exp p.1)^2-1)/2 *
        ((‖Channel.posteriorFluctuation prior s z y‖^2 : ℝ) -
          Channel.operatorTrace (Channel.posteriorCovariance prior s z) : ℂ) := by
  rw [channelCenteredTiltExponent, integral_channelComplexTiltExponent,
    channelComplexTiltExponent, eulerTiltExponent_eq_bilinear]
  push_cast
  ring

theorem channelCenteredTiltExponent_real
    (s τ : ℝ) (z Δ y : EuclideanSpace ℝ ι) :
    channelCenteredTiltExponent prior s z (channelComplexRealParameter τ Δ) y =
      ((channelEulerTiltExponent prior s τ z Δ y -
        ∫ w, channelEulerTiltExponent prior s τ z Δ w ∂Channel.posterior prior s z : ℝ) : ℂ) := by
  simp only [channelCenteredTiltExponent, channelComplexTiltExponent_real,
    integral_complex_ofReal, Complex.ofReal_sub]

theorem channelCenteredTiltExponent_normalizedDensity
    (s : ℝ) (z : EuclideanSpace ℝ ι) (p : EulerTiltParameter ι) (χ : ℂ) :
    normalizedDensity (Channel.posterior prior s z)
      (fun y => Complex.exp (χ * channelCenteredTiltExponent prior s z p y)) =
    normalizedDensity (Channel.posterior prior s z)
      (fun y => Complex.exp (χ * channelComplexTiltExponent prior s z p y)) := by
  have he : (fun y => Complex.exp (χ * channelCenteredTiltExponent prior s z p y)) =
      fun y => Complex.exp (-χ * ∫ w, channelComplexTiltExponent prior s z p w
        ∂Channel.posterior prior s z) * Complex.exp (χ * channelComplexTiltExponent prior s z p y) := by
    funext y
    rw [← Complex.exp_add]
    congr 1
    unfold channelCenteredTiltExponent
    ring
  rw [he, normalizedDensity_const_mul _ (Complex.exp_ne_zero _)]

theorem channelCenteredTiltExponent_density
    (s : ℝ) (z : EuclideanSpace ℝ ι) (p : EulerTiltParameter ι) :
    normalizedDensity (Channel.posterior prior s z)
      (fun y => Complex.exp (channelCenteredTiltExponent prior s z p y)) =
      channelComplexTiltDensity prior s z p := by
  change normalizedDensity _ _ = normalizedDensity _ _
  simpa only [one_mul] using
    channelCenteredTiltExponent_normalizedDensity prior s z p 1

/-- The actual unbounded centered quadratic is integrable against the real density. -/
theorem integrable_channelComplexCenteredJeffreys_real
    (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) :
    Integrable (fun y => channelComplexTiltDensity prior s z (channelComplexRealParameter τ Δ) y *
      channelCenteredTiltExponent prior s z (channelComplexRealParameter τ Δ) y)
      (Channel.posterior prior s z) := by
  let f := channelEulerTiltExponent prior s τ z Δ
  let μ := Channel.posterior prior s z
  have he : Integrable (fun y => Real.exp (f y)) μ :=
    integrable_exp_channelEulerTiltExponent prior s τ z Δ
  have ht : Integrable (fun y => f y - ∫ w, f w ∂μ) (μ.tilted f) := by
    rw [← posterior_channelEuler_eq_tilted prior s τ z Δ]
    exact (integrable_channelEulerTiltExponent_posterior prior s τ (s+τ) z Δ _).sub (integrable_const _)
  have hw := ((integrable_tilted_iff he _).mp ht).div_const (∫ w, Real.exp (f w) ∂μ)
  have hc := (@RCLike.ofRealLI ℂ _).toContinuousLinearMap.integrable_comp hw
  convert hc using 1
  funext y
  rw [channelComplexTiltDensity_real, channelCenteredTiltExponent_real]
  change ((Real.exp (f y) / ∫ w, Real.exp (f w) ∂μ : ℝ) : ℂ) *
    ((f y - ∫ w, f w ∂μ : ℝ) : ℂ) =
      ((Real.exp (f y) • (f y - ∫ w, f w ∂μ) / ∫ w, Real.exp (f w) ∂μ : ℝ) : ℂ)
  simp only [smul_eq_mul, Complex.ofReal_div, Complex.ofReal_mul]
  ring

/-- On the real restriction the genuine centered expectation is the actual finite Jeffreys sum. -/
theorem channelComplexCenteredJeffreys_real
    (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) :
    jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s+τ) (channelEulerPoint prior s τ z Δ)) ≠ ∞ ∧
    channelComplexCenteredJeffreys prior s z (channelComplexRealParameter τ Δ) =
      ((jeffreysDiv (Channel.posterior prior s z)
        (Channel.posterior prior (s+τ) (channelEulerPoint prior s τ z Δ))).toReal : ℂ) := by
  let f := channelEulerTiltExponent prior s τ z Δ
  let μ := Channel.posterior prior s z
  have hf : Integrable f μ := integrable_channelEulerTiltExponent_posterior prior s τ s z Δ z
  have he : Integrable (fun y => Real.exp (f y)) μ :=
    integrable_exp_channelEulerTiltExponent prior s τ z Δ
  have ht : Integrable f (μ.tilted f) := by
    rw [← posterior_channelEuler_eq_tilted prior s τ z Δ]
    exact integrable_channelEulerTiltExponent_posterior prior s τ (s+τ) z Δ _
  have hn := jeffreysDiv_real_tilt_ne_top hf he ht
  have hj := toReal_jeffreysDiv_real_tilt hf he ht
  rw [posterior_channelEuler_eq_tilted prior s τ z Δ]
  refine ⟨hn, ?_⟩
  have hcenter : (∫ y, f y - ∫ w, f w ∂μ ∂μ.tilted f) =
      (jeffreysDiv μ (μ.tilted f)).toReal := by
    let := isProbabilityMeasure_tilted he
    rw [integral_sub ht (integrable_const _)]
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using hj.symm
  rw [← hcenter, integral_tilted, ← integral_complex_ofReal]
  unfold channelComplexCenteredJeffreys
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => by
    dsimp only
    rw [channelComplexTiltDensity_real, channelCenteredTiltExponent_real]
    dsimp only [f, μ]
    simp only [smul_eq_mul, Complex.ofReal_mul])

theorem channelComplexCenteredJeffreys_posterior_pair
    (s t : ℝ) (z x : EuclideanSpace ℝ ι) :
    jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior t x) ≠ ∞ ∧
    channelComplexCenteredJeffreys prior s z
      (channelComplexRealParameter (t-s) (channelPosteriorPairDisplacement prior s t z x)) =
      ((jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior t x)).toReal : ℂ) := by
  have hp : channelEulerPoint prior s (t-s) z (channelPosteriorPairDisplacement prior s t z x) = x := by
    unfold channelEulerPoint channelPosteriorPairDisplacement
    module
  simpa only [add_sub_cancel, hp] using
    channelComplexCenteredJeffreys_real prior s (t-s) z (channelPosteriorPairDisplacement prior s t z x)

/-- Reverse RN representatives are centered only on their original full-measure set. -/
theorem centered_llr_posterior_pair (s t : ℝ) (z x : EuclideanSpace ℝ ι) :
    (fun y => llr (Channel.posterior prior t x) (Channel.posterior prior s z) y +
      (klDiv (Channel.posterior prior s z) (Channel.posterior prior t x)).toReal) =ᵐ[Channel.posterior prior s z]
    fun y => channelTestedExponent prior s z t x y -
      ∫ w, channelTestedExponent prior s z t x w ∂Channel.posterior prior s z := by
  filter_upwards [llr_posterior_pair_rev_eq prior s t z x] with y hy
  rw [hy, toReal_klDiv_posterior_pair]
  unfold channelTestedExponent
  ring

end SqrtDiffusion.Posterior
