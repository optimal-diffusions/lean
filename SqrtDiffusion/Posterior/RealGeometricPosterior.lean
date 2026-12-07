import SqrtDiffusion.Posterior.RealGeometricCovariance
import SqrtDiffusion.Posterior.HullInterpolation
import SqrtDiffusion.Posterior.EulerDensity

/-!
# Actual same-time Gaussian posterior chords

The geometric law is identified with the posterior at the straight spatial chord,
using the same real channel time and the actual likelihood. Endpoint Frobenius and
unhalved Hellinger bounds then supply covariance `≤2L` on the whole chord.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior

/-- Adding an observation-only constant does not change a normalized exponential tilt. -/
theorem tilted_add_constant {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (c : ℝ) :
    μ.tilted (fun x => f x + c) = μ.tilted f := by
  unfold Measure.tilted
  simp_rw [Real.exp_add, integral_mul_const]
  congr 1
  funext x
  congr 1
  exact mul_div_mul_right _ _ (Real.exp_ne_zero c)

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The exact real geometric interpolation of two same-time posteriors is the
posterior at the spatial chord. It is valid for all real interpolation parameters. -/
theorem posterior_geometric_interpolation_eq (u θ : ℝ) (a b : EuclideanSpace ℝ ι) :
    (Channel.posterior prior u a).tilted
      (fun x => θ * llr (Channel.posterior prior u b) (Channel.posterior prior u a) x) =
    Channel.posterior prior u ((1 - θ) • a + θ • b) := by
  let A := Real.log (∫ y, Real.exp ⟪b - a, Channel.posteriorFluctuation prior u a y⟫
    ∂Channel.posterior prior u a)
  have hllr : llr (Channel.posterior prior u b) (Channel.posterior prior u a) =ᵐ[
      Channel.posterior prior u a] fun y =>
      ⟪b - a, Channel.posteriorFluctuation prior u a y⟫ - A := by
    have hh := llr_posterior_pair_rev prior u u a b
    simpa only [sub_self, Real.exp_zero, sub_zero, zero_smul, one_smul, add_zero,
      one_pow, zero_mul, zero_div, channelPosteriorPairDisplacement,
      channelEulerTiltExponent, channelEulerExponent, zero_add, A] using hh
  have ht : (Channel.posterior prior u a).tilted
      (fun x => θ * llr (Channel.posterior prior u b) (Channel.posterior prior u a) x) =
      (Channel.posterior prior u a).tilted
        (fun x => θ * ⟪b - a, Channel.posteriorFluctuation prior u a x⟫ + (-θ * A)) := by
    apply tilted_congr
    filter_upwards [hllr] with x hx
    rw [hx]
    ring
  rw [ht, tilted_add_constant]
  have heq : (1 - θ) • a + θ • b = a + θ • (b - a) := by module
  rw [heq, posterior_spatial_eq_tilted]
  congr 1
  funext x
  simp only [inner_smul_left, RCLike.conj_to_real]

/-- Sharp dimension-free Frobenius bound on every actual same-time posterior chord. -/
theorem posterior_chord_covariance_le_two (u : ℝ) (a b : EuclideanSpace ℝ ι)
    {L : ℝ} (hL : 0 ≤ L)
    (hcovA : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u a)) ≤ L)
    (hcovB : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u b)) ≤ L)
    (hH : squaredHellinger (Channel.posterior prior u a) (Channel.posterior prior u b) ≤ 1 / 16)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (frobeniusSq
      (channelCovarianceMatrix prior u ((1 - θ) • a + θ • b))) ≤ 2 * L := by
  have hsignal (x : EuclideanSpace ℝ ι) :=
    sqrt_frobeniusSq_realCenteredSecondMoment_signal_posterior prior u u x
  simp only [sub_self, Real.exp_zero, one_pow, one_mul] at hsignal
  have h := sqrt_covariance_geometric_interpolation_le_two
    (posterior_pair_absolutelyContinuous prior u u a b)
    (posterior_pair_absolutelyContinuous prior u u b a)
    (fun x => Real.exp u • x) (by fun_prop)
    ((Channel.memLp_posterior_nat prior u a 2).const_smul (Real.exp u))
    ((Channel.memLp_posterior_nat prior u b 2).const_smul (Real.exp u))
    hL (by rw [hsignal]; exact hcovA) (by rw [hsignal]; exact hcovB) hH θ hθ
  rw [posterior_geometric_interpolation_eq prior u θ a b, hsignal] at h
  exact h

/-- Exact continuous-linear-map Frobenius version of the actual chord bound. -/
theorem posterior_chord_clm_covariance_le_two [DecidableEq ι]
    (u : ℝ) (a b : EuclideanSpace ℝ ι) {L : ℝ} (hL : 0 ≤ L)
    (hcovA : Real.sqrt (clmFrobeniusSq (Channel.posteriorCovariance prior u a)) ≤ L)
    (hcovB : Real.sqrt (clmFrobeniusSq (Channel.posteriorCovariance prior u b)) ≤ L)
    (hH : squaredHellinger (Channel.posterior prior u a) (Channel.posterior prior u b) ≤ 1 / 16)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (clmFrobeniusSq
      (Channel.posteriorCovariance prior u ((1 - θ) • a + θ • b))) ≤ 2 * L := by
  simp only [clmFrobeniusSq_posteriorCovariance, channelCovMat] at *
  exact posterior_chord_covariance_le_two prior u a b hL hcovA hcovB hH θ hθ

/-- Actual covariance operator control without a trace or dimension factor. -/
theorem posterior_chord_covariance_apply_le_two (u : ℝ) (a b : EuclideanSpace ℝ ι)
    {L : ℝ} (hL : 0 ≤ L)
    (hcovA : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u a)) ≤ L)
    (hcovB : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u b)) ≤ L)
    (hH : squaredHellinger (Channel.posterior prior u a) (Channel.posterior prior u b) ≤ 1 / 16)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (v : EuclideanSpace ℝ ι) :
    ‖Channel.posteriorCovariance prior u ((1 - θ) • a + θ • b) v‖ ≤ 2 * L * ‖v‖ := by
  rw [← SqrtDiffusion.Tests.gaussianMatrixLinearMap_channelCovariance]
  exact (norm_gaussianMatrixLinearMap_le_frobenius _ v).trans
    (mul_le_mul_of_nonneg_right
      (posterior_chord_covariance_le_two prior u a b hL hcovA hcovB hH θ hθ) (norm_nonneg _))

/-- Operator norm bound follows from the same Frobenius certificate, dimension-free. -/
theorem posterior_chord_covariance_opNorm_le_two (u : ℝ) (a b : EuclideanSpace ℝ ι)
    {L : ℝ} (hL : 0 ≤ L)
    (hcovA : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u a)) ≤ L)
    (hcovB : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u b)) ≤ L)
    (hH : squaredHellinger (Channel.posterior prior u a) (Channel.posterior prior u b) ≤ 1 / 16)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ‖Channel.posteriorCovariance prior u ((1 - θ) • a + θ • b)‖ ≤ 2 * L := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  exact posterior_chord_covariance_apply_le_two prior u a b hL hcovA hcovB hH θ hθ

/-- Two endpoint certificates give the actual mean secant, by integrating covariance
along their spatial chord. No intermediate starting execution is used. -/
theorem posterior_mean_secant_le_two (hprior : MemLp id 2 prior)
    (u : ℝ) (a b : EuclideanSpace ℝ ι) {L : ℝ} (hL : 0 ≤ L)
    (hcovA : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u a)) ≤ L)
    (hcovB : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u b)) ≤ L)
    (hH : squaredHellinger (Channel.posterior prior u a) (Channel.posterior prior u b) ≤ 1 / 16) :
    ‖Channel.posteriorMean prior u b - Channel.posteriorMean prior u a‖ ≤ 2 * L * ‖b - a‖ := by
  let f : ℝ → EuclideanSpace ℝ ι := fun θ => Channel.posteriorMean prior u (a + θ • (b - a))
  let f' : ℝ → EuclideanSpace ℝ ι := fun θ =>
    Channel.posteriorCovariance prior u (a + θ • (b - a)) (b - a)
  have hf (θ : ℝ) (_ : θ ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivWithinAt f (f' θ) (Set.Icc (0 : ℝ) 1) θ := by
    have hpath : HasDerivAt (fun t : ℝ => a + t • (b - a)) (b - a) θ := by
      convert (hasDerivAt_const θ a).add ((hasDerivAt_id θ).smul_const (b - a)) using 1
      · rfl
      · simp only [zero_add, one_smul]
    exact ((Channel.hasFDerivAt_posteriorMean prior hprior u _).comp_hasDerivAt θ hpath).hasDerivWithinAt
  have hb (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : ‖f' θ‖ ≤ 2 * L * ‖b - a‖ := by
    have heq : a + θ • (b - a) = (1 - θ) • a + θ • b := by module
    dsimp [f']
    rw [heq]
    exact posterior_chord_covariance_apply_le_two prior u a b hL hcovA hcovB hH θ hθ (b - a)
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hb
    (convex_Icc (0 : ℝ) 1) (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num)
    (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num)
  simpa [f] using hh

end SqrtDiffusion.Posterior
