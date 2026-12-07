import SqrtDiffusion.Predictor.NovemberCenteredLikelihood
import SqrtDiffusion.Predictor.NovemberComplexMomentBounds

/-! Apply the November complex moment estimates to the actual Gaussian posterior,
with no change to the underlying law or normalization. -/

open MeasureTheory SqrtDiffusion.Posterior
open scoped RealInnerProductSpace
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The high-weight contribution to the second moment is exponentially small
in the chosen moment order, with the base posterior's fourth moment as prefactor. -/
theorem centeredLikelihood_rare_second_moment (s : ℝ) (z : EuclideanSpace ℝ ι)
    (v : EulerTiltParameter ι) {p ℓ : ℝ} (hp : 4 ≤ p)
    (hE : Integrable (fun x => Real.exp (p*((centeredLikelihood prior s z v x).re +
        |(centeredLikelihood prior s z v x).im|))) (Channel.posterior prior s z))
    (hBd : (∫ x, Real.exp (p*((centeredLikelihood prior s z v x).re +
        |(centeredLikelihood prior s z v x).im|)) ∂Channel.posterior prior s z) ≤ Real.exp ℓ)
    (hSmall : (2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2) ≤ 1/16) :
    (∫ x, ‖Channel.posteriorFluctuation prior s z x‖ ^ 2 *
      expCutoffTail (channelComplexTiltDensity prior s z v) x ∂Channel.posterior prior s z) ≤
    Real.sqrt (∫ x, ‖Channel.posteriorFluctuation prior s z x‖ ^ 4 ∂Channel.posterior prior s z) *
      Real.sqrt (Real.exp (2-p) * ((4/3:ℝ)^p * Real.exp ℓ)) := by
  have hZ := (centeredLikelihood_normalizer prior s z v hp hE hBd hSmall).1
  have hU := measurable_channelComplexTilt_signal prior s z
  have hU4 := (Channel.memLp_posteriorFluctuation prior s z 4).integrable_norm_pow'
  have hd := normalized_exp_tail_weighted (Channel.posterior prior s z) (p := p)
    (by linarith) hZ (centeredLikelihood_measurable prior s z v) (hU.norm.pow_const 2)
    (fun _ => sq_nonneg _) (by simpa only [← pow_mul] using hU4) hE hBd
  have hρeq : (fun x => Complex.exp (centeredLikelihood prior s z v x) /
      (∫ y, Complex.exp (centeredLikelihood prior s z v y) ∂Channel.posterior prior s z)) =
      channelComplexTiltDensity prior s z v :=
    funext (centeredLikelihood_normalized prior s z v)
  change (∫ x, _ * expCutoffTail _ x ∂_) ≤ _ at hd
  rw [hρeq] at hd
  simpa only [← pow_mul] using hd

theorem centeredLikelihood_density_memLp_two (s : ℝ) (z : EuclideanSpace ℝ ι)
    (v : EulerTiltParameter ι) {p ℓ : ℝ} (hp : 4 ≤ p)
    (hE : Integrable (fun x => Real.exp (p*((centeredLikelihood prior s z v x).re +
        |(centeredLikelihood prior s z v x).im|))) (Channel.posterior prior s z))
    (hBd : (∫ x, Real.exp (p*((centeredLikelihood prior s z v x).re +
        |(centeredLikelihood prior s z v x).im|)) ∂Channel.posterior prior s z) ≤ Real.exp ℓ)
    (hSmall : (2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2) ≤ 1/16) :
    MemLp (channelComplexTiltDensity prior s z v) 2 (Channel.posterior prior s z) := by
  let μ := Channel.posterior prior s z
  let B := centeredLikelihood prior s z v
  let ρ := channelComplexTiltDensity prior s z v
  let Z := ∫ x, Complex.exp (B x) ∂μ
  have hZ := (centeredLikelihood_normalizer prior s z v hp hE hBd hSmall).1
  have hBm := centeredLikelihood_measurable prior s z v
  have hρeq (x) : Complex.exp (B x) / Z = ρ x :=
    centeredLikelihood_normalized prior s z v x
  have hρm : Measurable ρ := by
    have ht : Measurable (fun x => Complex.exp (B x) / Z) := by
      have : Measurable B := hBm
      fun_prop
    rw [← funext hρeq]
    exact ht
  have hρsq : Integrable (fun x => ‖ρ x‖ ^ 2) μ := by
    rw [← funext hρeq]
    exact normalized_exp_integrable_sq μ (by linarith) hZ hBm hE
  exact (memLp_two_iff_integrable_sq_norm hρm.aestronglyMeasurable).2 hρsq

/-- A single projected velocity component is bounded by the true directional
covariance, even when the posterior covariance trace is much larger. -/
theorem centeredLikelihood_directional_velocity (s : ℝ) (z u : EuclideanSpace ℝ ι)
    (v : EulerTiltParameter ι) {p ℓ : ℝ} (hp : 4 ≤ p)
    (hE : Integrable (fun x => Real.exp (p*((centeredLikelihood prior s z v x).re +
        |(centeredLikelihood prior s z v x).im|))) (Channel.posterior prior s z))
    (hBd : (∫ x, Real.exp (p*((centeredLikelihood prior s z v x).re +
        |(centeredLikelihood prior s z v x).im|)) ∂Channel.posterior prior s z) ≤ Real.exp ℓ)
    (hSmall : (2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2) ≤ 1/16) :
    ‖Complex.exp v.1 * (∫ x, (⟪u, Channel.posteriorFluctuation prior s z x⟫ : ℂ) *
      channelComplexTiltDensity prior s z v x ∂Channel.posterior prior s z)‖ ≤
    Real.exp v.1.re * (Real.sqrt (⟪Channel.posteriorCovariance prior s z u, u⟫) *
      Real.sqrt (4*((2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2)))) := by
  let μ := Channel.posterior prior s z
  let U := Channel.posteriorFluctuation prior s z
  let f := fun x => ⟪u, U x⟫
  let ρ := channelComplexTiltDensity prior s z v
  have hbound := (centeredLikelihood_normalizer prior s z v hp hE hBd hSmall).2
  have hρLp := centeredLikelihood_density_memLp_two prior s z v hp hE hBd hSmall
  have hρm : Measurable ρ :=
    (by
      have hB := centeredLikelihood_measurable prior s z v
      have hm : Measurable (fun x => Complex.exp (centeredLikelihood prior s z v x) /
        (∫ y, Complex.exp (centeredLikelihood prior s z v y) ∂μ)) := by fun_prop
      change Measurable (channelComplexTiltDensity prior s z v)
      rw [← funext (centeredLikelihood_normalized prior s z v)]
      exact hm)
  have hρ2 : Integrable (fun x => ‖ρ x - 1‖ ^ 2) μ :=
    (hρLp.sub (memLp_const (1 : ℂ))).integrable_norm_pow (by norm_num)
  have hf : MemLp f 2 μ := (Channel.memLp_posteriorFluctuation prior s z 2).const_inner (𝕜 := ℝ) u
  have hfm : Measurable f := by
    have hU : Measurable U := measurable_channelComplexTilt_signal prior s z
    unfold f
    fun_prop
  have hf0 : (∫ x, f x ∂μ) = 0 := by
    unfold f
    rw [integral_inner (integrable_channelComplexTilt_signal prior s z) u]
    exact congrArg (fun w => ⟪u, w⟫) (Channel.integral_posteriorFluctuation prior s z) |>.trans (inner_zero_right _)
  have hC : (∫ x, f x ^ 2 ∂μ) = ⟪Channel.posteriorCovariance prior s z u, u⟫ := by
    rw [posteriorCovariance_inner_eq_fluctuation]
    simp only [pow_two, μ, U, f]
  rw [norm_mul, Complex.norm_exp]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine (centered_directional_integral_norm_le μ hfm hρm (hf.integrable (by norm_num))
    hf0 hf.integrable_sq hρ2).trans ?_
  rw [hC]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbound) (Real.sqrt_nonneg _)

end SqrtDiffusion.Predictor.NovemberCausal
