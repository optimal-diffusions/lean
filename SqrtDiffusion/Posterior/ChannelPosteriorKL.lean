import SqrtDiffusion.Posterior.ChannelEulerTilt
import SqrtDiffusion.Posterior.InterpolationKL

/-! # Finite KL divergences between actual Gaussian posteriors -/
noncomputable section
open MeasureTheory ProbabilityTheory MeasureTheory.Measure
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The displacement expressing an arbitrary second posterior through the global Euler identity. -/
def channelPosteriorPairDisplacement (s u : ℝ) (z x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  x - z - (Real.exp (u - s) - 1) • Channel.posteriorMean prior s z

theorem posterior_pair_eq_tilted (s u : ℝ) (z x : EuclideanSpace ℝ ι) :
    Channel.posterior prior u x = (Channel.posterior prior s z).tilted
      (channelEulerTiltExponent prior s (u - s) z (channelPosteriorPairDisplacement prior s u z x)) := by
  have heq : channelEulerPoint prior s (u - s) z (channelPosteriorPairDisplacement prior s u z x) = x := by
    unfold channelEulerPoint channelPosteriorPairDisplacement
    module
  have h := posterior_channelEuler_eq_tilted prior s (u - s) z (channelPosteriorPairDisplacement prior s u z x)
  simpa only [add_sub_cancel, heq] using h

/-- Every real Euler exponent is integrable under every actual posterior,
even if the probability prior has no moments. -/
theorem integrable_channelEulerTiltExponent_posterior (s τ t : ℝ)
    (z Δ w : EuclideanSpace ℝ ι) :
    Integrable (channelEulerTiltExponent prior s τ z Δ) (Channel.posterior prior t w) := by
  have hU : MemLp (Channel.posteriorFluctuation prior s z) 2 (Channel.posterior prior t w) :=
    ((Channel.memLp_posterior_nat prior t w 2).const_smul (Real.exp s)).sub (memLp_const _)
  have hi := hU.integrable (by norm_num)
  have hi2 := hU.integrable_norm_pow'
  unfold channelEulerTiltExponent channelEulerExponent
  exact (hi.const_inner _).sub ((hi2.const_mul _).div_const 2)

theorem posterior_pair_absolutelyContinuous (s u : ℝ) (z x : EuclideanSpace ℝ ι) :
    Channel.posterior prior s z ≪ Channel.posterior prior u x :=
  (Channel.posterior_absolutelyContinuous prior s z).trans
    (Channel.absolutelyContinuous_posterior prior u x)

/-- Exact logarithmic likelihood ratio; its sign is relative to the original posterior law. -/
theorem llr_posterior_pair (s u : ℝ) (z x : EuclideanSpace ℝ ι) :
    llr (Channel.posterior prior s z) (Channel.posterior prior u x) =ᵐ[Channel.posterior prior s z]
      fun y => -channelEulerTiltExponent prior s (u - s) z
        (channelPosteriorPairDisplacement prior s u z x) y +
        Real.log (∫ y, Real.exp (channelEulerTiltExponent prior s (u - s) z
          (channelPosteriorPairDisplacement prior s u z x) y) ∂Channel.posterior prior s z) := by
  rw [posterior_pair_eq_tilted prior s u z x]
  have h := llr_tilted_right (μ := Channel.posterior prior s z) (ν := Channel.posterior prior s z)
    (f := channelEulerTiltExponent prior s (u - s) z (channelPosteriorPairDisplacement prior s u z x)) (Measure.AbsolutelyContinuous.refl (Channel.posterior prior s z))
    (integrable_exp_channelEulerTiltExponent prior s (u - s) z (channelPosteriorPairDisplacement prior s u z x))
  filter_upwards [h, llr_self (Channel.posterior prior s z)] with y hy hself
  simp only [hy, hself, Pi.zero_apply, add_zero]

theorem integrable_llr_posterior_pair (s u : ℝ) (z x : EuclideanSpace ℝ ι) :
    Integrable (llr (Channel.posterior prior s z) (Channel.posterior prior u x))
      (Channel.posterior prior s z) := by
  rw [posterior_pair_eq_tilted prior s u z x]
  apply integrable_llr_tilted_right (μ := Channel.posterior prior s z) (ν := Channel.posterior prior s z)
    (f := channelEulerTiltExponent prior s (u - s) z (channelPosteriorPairDisplacement prior s u z x)) (Measure.AbsolutelyContinuous.refl _)
  · exact integrable_channelEulerTiltExponent_posterior prior s (u - s) s z _ z
  · exact (integrable_const (0 : ℝ)).congr (llr_self _).symm
  · exact integrable_exp_channelEulerTiltExponent prior s (u - s) z _

/-- All posterior-pair KL divergences are finite without prior-moment assumptions. -/
theorem klDiv_posterior_pair_ne_top (s u : ℝ) (z x : EuclideanSpace ℝ ι) :
    InformationTheory.klDiv (Channel.posterior prior s z) (Channel.posterior prior u x) ≠ ∞ :=
  InformationTheory.klDiv_ne_top (posterior_pair_absolutelyContinuous prior s u z x)
    (integrable_llr_posterior_pair prior s u z x)

/-- The real KL identity is exported only after proving actual finiteness. -/
theorem toReal_klDiv_posterior_pair (s u : ℝ) (z x : EuclideanSpace ℝ ι) :
    (InformationTheory.klDiv (Channel.posterior prior s z) (Channel.posterior prior u x)).toReal =
      -(∫ y, channelEulerTiltExponent prior s (u - s) z
        (channelPosteriorPairDisplacement prior s u z x) y ∂Channel.posterior prior s z) +
      Real.log (∫ y, Real.exp (channelEulerTiltExponent prior s (u - s) z
        (channelPosteriorPairDisplacement prior s u z x) y) ∂Channel.posterior prior s z) := by
  rw [InformationTheory.toReal_klDiv (posterior_pair_absolutelyContinuous prior s u z x)
    (integrable_llr_posterior_pair prior s u z x)]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
  rw [integral_congr_ae (llr_posterior_pair prior s u z x),
    integral_add (f := fun y => -channelEulerTiltExponent prior s (u - s) z
      (channelPosteriorPairDisplacement prior s u z x) y)
      (g := fun _ => Real.log (∫ y, Real.exp (channelEulerTiltExponent prior s (u - s) z
        (channelPosteriorPairDisplacement prior s u z x) y) ∂Channel.posterior prior s z))
      (integrable_channelEulerTiltExponent_posterior prior s (u - s) s z _ z |>.neg)
      (integrable_const _), integral_neg]
  simp

/-- The normalized fluctuation at one point has this exact mean under another posterior. -/
theorem integral_posteriorFluctuation_other (s u : ℝ) (z x : EuclideanSpace ℝ ι) :
    (∫ y, Channel.posteriorFluctuation prior u x y ∂Channel.posterior prior s z) =
      Real.exp (u - s) • Channel.posteriorMean prior s z - Channel.posteriorMean prior u x := by
  have hi : Integrable (fun y => Real.exp u • y) (Channel.posterior prior s z) :=
    ((Channel.memLp_posterior_nat prior s z 2).const_smul (Real.exp u)).integrable (by norm_num)
  unfold Channel.posteriorFluctuation
  rw [integral_sub hi (integrable_const _), integral_smul]
  simp only [integral_const, probReal_univ, one_smul]
  have he : Real.exp (u - s) * Real.exp s = Real.exp u := by rw [← Real.exp_add]; congr 1; ring
  rw [Channel.posteriorMean_eq_smul_integral prior s z, smul_smul, he]

theorem posterior_spatial_eq_tilted (u : ℝ) (x Δ : EuclideanSpace ℝ ι) :
    Channel.posterior prior u (x + Δ) = (Channel.posterior prior u x).tilted
      (fun y => ⟪Δ, Channel.posteriorFluctuation prior u x y⟫) := by
  have h := posterior_channelEuler_eq_tilted prior u 0 x Δ
  have heq : channelEulerTiltExponent prior u 0 x Δ = fun y => ⟪Δ, Channel.posteriorFluctuation prior u x y⟫ := by
    funext y
    simp [channelEulerTiltExponent, channelEulerExponent]
  rw [heq] at h
  simpa [channelEulerPoint] using h

/-- Concrete three-point identity with its signed mixed-time mean correction.
Every KL in this equality is finite by the independent posterior-pair theorem. -/
theorem toReal_klDiv_posterior_spatial_threepoint (s u : ℝ) (z x Δ : EuclideanSpace ℝ ι) :
    (InformationTheory.klDiv (Channel.posterior prior s z) (Channel.posterior prior u (x + Δ))).toReal =
      (InformationTheory.klDiv (Channel.posterior prior s z) (Channel.posterior prior u x)).toReal -
        ⟪Δ, Real.exp (u - s) • Channel.posteriorMean prior s z - Channel.posteriorMean prior u x⟫ +
        Real.log (∫ y, Real.exp ⟪Δ, Channel.posteriorFluctuation prior u x y⟫ ∂Channel.posterior prior u x) := by
  let f := fun y => ⟪Δ, Channel.posteriorFluctuation prior u x y⟫
  have hiU : Integrable (Channel.posteriorFluctuation prior u x) (Channel.posterior prior s z) :=
    (((Channel.memLp_posterior_nat prior s z 2).const_smul (Real.exp u)).sub (memLp_const _)).integrable (by norm_num)
  have hif : Integrable f (Channel.posterior prior s z) := hiU.const_inner Δ
  have hie : Integrable (fun y => Real.exp (f y)) (Channel.posterior prior u x) := by
    simpa only [f, channelEulerTiltExponent, channelEulerExponent, Real.exp_zero, sub_self,
      zero_smul, one_smul, zero_add, one_pow, zero_mul, zero_div, sub_zero] using
      integrable_exp_channelEulerTiltExponent prior u 0 x Δ
  have h := integral_llr_tilted_right (μ := Channel.posterior prior s z) (ν := Channel.posterior prior u x)
    (f := f) (posterior_pair_absolutelyContinuous prior s u z x) hif hie
    (integrable_llr_posterior_pair prior s u z x)
  rw [← posterior_spatial_eq_tilted] at h
  rw [InformationTheory.toReal_klDiv_of_measure_eq (posterior_pair_absolutelyContinuous prior s u z (x + Δ)) (by simp),
    InformationTheory.toReal_klDiv_of_measure_eq (posterior_pair_absolutelyContinuous prior s u z x) (by simp)]
  rw [show (∫ y, f y ∂Channel.posterior prior s z) =
    ⟪Δ, Real.exp (u - s) • Channel.posteriorMean prior s z - Channel.posteriorMean prior u x⟫ by
      rw [integral_inner hiU Δ, integral_posteriorFluctuation_other]] at h
  exact h

end SqrtDiffusion.Posterior
