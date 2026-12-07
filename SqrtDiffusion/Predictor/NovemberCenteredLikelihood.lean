import SqrtDiffusion.Predictor.NovemberCausalPosteriorMargins
import SqrtDiffusion.Predictor.NovemberComplexNormalizer

/-! Center the exact Gaussian channel log likelihood at its base posterior.
This changes its partition by a scalar and leaves its normalized tilt unchanged. -/

open MeasureTheory SqrtDiffusion.Posterior SqrtDiffusion.Oracle
open scoped RealInnerProductSpace
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def centeredLikelihood (s : ℝ) (z : EuclideanSpace ℝ ι) (p : EulerTiltParameter ι) (x : EuclideanSpace ℝ ι) : ℂ :=
  channelComplexTiltExponent prior s z p x +
    ((Complex.exp p.1) ^ 2 - 1) / 2 * Complex.ofReal (Matrix.trace (channelCovarianceMatrix prior s z))

/-- The source form with the genuine centered quadratic fluctuation. -/
theorem centeredLikelihood_eq_source (s : ℝ) (z : EuclideanSpace ℝ ι)
    (p : EulerTiltParameter ι) (x : EuclideanSpace ℝ ι) :
    centeredLikelihood prior s z p x =
      (Complex.exp p.1 - 1) * Complex.ofReal
        (⟪z - Channel.posteriorMean prior s z, Channel.posteriorFluctuation prior s z x⟫) +
      Complex.exp p.1 * complexBilinearRealDot p.2 (Channel.posteriorFluctuation prior s z x) -
      ((Complex.exp p.1)^2-1)/2 *
        Complex.ofReal (‖Channel.posteriorFluctuation prior s z x‖^2 -
          Matrix.trace (channelCovarianceMatrix prior s z)) := by
  unfold centeredLikelihood channelComplexTiltExponent eulerTiltExponent
  rw [Complex.ofReal_sub]
  ring

theorem centeredLikelihood_exp (s : ℝ) (z : EuclideanSpace ℝ ι) (p : EulerTiltParameter ι) (x : EuclideanSpace ℝ ι) :
    Complex.exp (centeredLikelihood prior s z p x) =
      Complex.exp (((Complex.exp p.1)^2-1)/2 *
        Complex.ofReal (Matrix.trace (channelCovarianceMatrix prior s z))) *
        Complex.exp (channelComplexTiltExponent prior s z p x) := by
  rw [centeredLikelihood, Complex.exp_add]; exact mul_comm _ _

theorem centeredLikelihood_partition (s : ℝ) (z : EuclideanSpace ℝ ι) (p : EulerTiltParameter ι) :
    (∫ x, Complex.exp (centeredLikelihood prior s z p x) ∂Channel.posterior prior s z) =
      Complex.exp (((Complex.exp p.1)^2-1)/2 *
        Complex.ofReal (Matrix.trace (channelCovarianceMatrix prior s z))) *
        channelComplexTiltPartition prior s z p := by
  simp only [centeredLikelihood_exp, integral_const_mul, channelComplexTiltPartition]

theorem centeredLikelihood_normalized (s : ℝ) (z : EuclideanSpace ℝ ι) (p : EulerTiltParameter ι) (x : EuclideanSpace ℝ ι) :
    normalizedDensity (Channel.posterior prior s z)
      (fun y => Complex.exp (centeredLikelihood prior s z p y)) x =
        channelComplexTiltDensity prior s z p x := by
  change Complex.exp (centeredLikelihood prior s z p x) /
      (∫ y, Complex.exp (centeredLikelihood prior s z p y) ∂Channel.posterior prior s z) =
    Complex.exp (channelComplexTiltExponent prior s z p x) /
      channelComplexTiltPartition prior s z p
  rw [centeredLikelihood_exp, centeredLikelihood_partition, mul_div_mul_left]
  exact Complex.exp_ne_zero _

set_option backward.isDefEq.respectTransparency false in
theorem centeredLikelihood_integrable_integral_zero (s : ℝ) (z : EuclideanSpace ℝ ι) (p : EulerTiltParameter ι) :
    Integrable (centeredLikelihood prior s z p) (Channel.posterior prior s z) ∧
    (∫ x, centeredLikelihood prior s z p x ∂Channel.posterior prior s z) = 0 := by
  let U := Channel.posteriorFluctuation prior s z
  let ν := Channel.posterior prior s z
  let r := z - Channel.posteriorMean prior s z
  let c := ((Complex.exp p.1)^2-1)/2
  have hu := integrable_channelComplexTilt_signal prior s z
  have hm := integral_channelComplexTilt_signal prior s z
  change Integrable U ν at hu
  change (∫ x, U x ∂ν) = 0 at hm
  have hsq : Integrable (fun x => ‖U x‖ ^ 2) ν :=
    (Channel.memLp_posteriorFluctuation prior s z 2).integrable_norm_pow'
  let P : EuclideanSpace ℝ ι →L[ℝ] ℂ := (@RCLike.ofRealLI ℂ _).toContinuousLinearMap.comp
    (innerSL ℝ r)
  have hp : Integrable (fun x => (⟪r, U x⟫ : ℂ)) ν := P.integrable_comp hu
  have hpi : (∫ x, (⟪r, U x⟫ : ℂ) ∂ν) = 0 := by
    change (∫ x, P (U x) ∂ν) = 0
    calc
      _ = P (∫ x, U x ∂ν) := P.integral_comp_comm hu
      _ = 0 := by rw [hm, map_zero]
  have hcoordI (i : ι) : Integrable (fun x => ((U x i : ℝ) : ℂ)) ν :=
    (@RCLike.ofRealLI ℂ _).toContinuousLinearMap.integrable_comp
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hu)
  have hcoord (i : ι) : (∫ x, ((U x i : ℝ) : ℂ) ∂ν) = 0 := by
    rw [integral_complex_ofReal]
    have h : (∫ x, (EuclideanSpace.proj (𝕜 := ℝ) i) (U x) ∂ν) = 0 := by
      calc
        _ = (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ x, U x ∂ν) :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hu
        _ = 0 := by rw [hm, map_zero]
    exact_mod_cast h
  have hd : Integrable (fun x => complexBilinearRealDot p.2 (U x)) ν := by
    unfold complexBilinearRealDot
    exact integrable_finsetSum _ (fun i _ => (hcoordI i).const_mul _)
  have hdi : (∫ x, complexBilinearRealDot p.2 (U x) ∂ν) = 0 := by
    unfold complexBilinearRealDot
    rw [integral_finsetSum _ (fun i _ => (hcoordI i).const_mul _)]
    simp [integral_const_mul, hcoord]
  have hsc : Integrable (fun x => ((‖U x‖ ^ 2 : ℝ) : ℂ)) ν :=
    (@RCLike.ofRealLI ℂ _).toContinuousLinearMap.integrable_comp hsq
  let F := fun x => (Complex.exp p.1-1) * (⟪r, U x⟫ : ℂ)
  let G := fun x => Complex.exp p.1 * complexBilinearRealDot p.2 (U x)
  let H := fun x => c * Complex.ofReal (‖U x‖^2)
  let d := c * Complex.ofReal (Matrix.trace (channelCovarianceMatrix prior s z))
  have hF : Integrable F ν := hp.const_mul _
  have hG : Integrable G ν := hd.const_mul _
  have hH : Integrable H ν := hsc.const_mul _
  refine ⟨((hF.add hG).sub hH).add (integrable_const d), ?_⟩
  change (∫ x, ((F + G) - H) x + d ∂ν) = 0
  rw [integral_add ((hF.add hG).sub hH) (integrable_const d)]
  change (∫ x, (F + G) x - H x ∂ν) + (∫ _x, d ∂ν) = 0
  rw [integral_sub (hF.add hG) hH]
  change (∫ x, F x + G x ∂ν) - (∫ x, H x ∂ν) + (∫ _x, d ∂ν) = 0
  rw [integral_add hF hG]
  have hF0 : (∫ x, F x ∂ν) = 0 := by
    change (∫ x, (Complex.exp p.1 - 1) * (⟪r, U x⟫ : ℂ) ∂ν) = 0
    rw [integral_const_mul, hpi, mul_zero]
  have hG0 : (∫ x, G x ∂ν) = 0 := by
    change (∫ x, Complex.exp p.1 * complexBilinearRealDot p.2 (U x) ∂ν) = 0
    rw [integral_const_mul, hdi, mul_zero]
  have hHd : (∫ x, H x ∂ν) = d := by
    change (∫ x, c * Complex.ofReal (‖U x‖ ^ 2) ∂ν) = d
    rw [integral_const_mul, integral_complex_ofReal]
    unfold d
    congr 2
    exact (posteriorTrace_eq_centered_secondMoment prior s z).symm
  rw [hF0, hG0, hHd]
  have hν : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, zero_add, zero_sub,
    neg_add_cancel]


theorem centeredLikelihood_measurable (s : ℝ) (z : EuclideanSpace ℝ ι)
    (p : EulerTiltParameter ι) : Measurable (centeredLikelihood prior s z p) := by
  unfold centeredLikelihood channelComplexTiltExponent eulerTiltExponent complexBilinearRealDot
  have hU := measurable_channelComplexTilt_signal prior s z
  fun_prop

theorem centeredLikelihood_normalizer (s : ℝ) (z : EuclideanSpace ℝ ι)
    (v : EulerTiltParameter ι) {p ℓ : ℝ} (hp : 4 ≤ p)
    (hE : Integrable (fun x => Real.exp (p*((centeredLikelihood prior s z v x).re +
        |(centeredLikelihood prior s z v x).im|))) (Channel.posterior prior s z))
    (hBd : (∫ x, Real.exp (p*((centeredLikelihood prior s z v x).re +
        |(centeredLikelihood prior s z v x).im|)) ∂Channel.posterior prior s z) ≤ Real.exp ℓ)
    (hSmall : (2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2) ≤ 1/16) :
    (3/4:ℝ) ≤ ‖∫ x, Complex.exp (centeredLikelihood prior s z v x)
      ∂Channel.posterior prior s z‖ ∧
    (∫ x, ‖channelComplexTiltDensity prior s z v x - 1‖^2 ∂Channel.posterior prior s z) ≤
      4*((2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2)) := by
  let B := centeredLikelihood prior s z v
  let ν := Channel.posterior prior s z
  obtain ⟨hB, h0⟩ := centeredLikelihood_integrable_integral_zero prior s z v
  have hRe : Integrable (fun x => (B x).re) ν := Complex.reCLM.integrable_comp hB
  have hIm : Integrable (fun x => (B x).im) ν := Complex.imCLM.integrable_comp hB
  have hr : (∫ x, (B x).re ∂ν) = 0 := by
    calc
      _ = Complex.reCLM (∫ x, B x ∂ν) := Complex.reCLM.integral_comp_comm hB
      _ = 0 := by rw [h0, map_zero]
  have hi : (∫ x, (B x).im ∂ν) = 0 := by
    calc
      _ = Complex.imCLM (∫ x, B x ∂ν) := Complex.imCLM.integral_comp_comm hB
      _ = 0 := by rw [h0, map_zero]
  have hplus : (∫ x, (B x).re + (B x).im ∂ν) = 0 := by rw [integral_add hRe hIm, hr, hi, add_zero]
  have hminus : (∫ x, (B x).re - (B x).im ∂ν) = 0 := by rw [integral_sub hRe hIm, hr, hi, sub_zero]
  obtain ⟨_, _, hZ, hρ⟩ := complex_normalizer_of_potential ν B
    (centeredLikelihood_measurable prior s z v) (hRe.add hIm) (hRe.sub hIm) hplus hminus
    hp hE hBd hSmall
  exact ⟨hZ, by simpa only [B, ν, centeredLikelihood_normalized] using hρ⟩

end SqrtDiffusion.Predictor.NovemberCausal
