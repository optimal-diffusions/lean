import SqrtDiffusion.CurrentMatching.Picard.Initial
import SqrtDiffusion.Predictor.NovemberPriorAnalytic

/-! Genuine centered likelihood integrals on the entire positive damping
domain, including their joint complex differentiability and real posterior law. -/
noncomputable section
open MeasureTheory SqrtDiffusion.Posterior
open scoped RealInnerProductSpace
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.Predictor.NovemberCausal
variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def centeringFactor (s : ℝ) (z : EuclideanSpace ℝ ι) (v : EulerTiltParameter ι) : ℂ :=
  Complex.exp (((Complex.exp v.1)^2-1)/2 * (Matrix.trace (channelCovarianceMatrix prior s z):ℝ))

def centeredMoment (s : ℝ) (z : EuclideanSpace ℝ ι)
    (V : EuclideanSpace ℝ ι → ℂ) (v : EulerTiltParameter ι) : ℂ :=
  ∫ x, Complex.exp (centeredLikelihood prior s z v x)*V x ∂SqrtDiffusion.Channel.posterior prior s z

theorem integrable_rawMoment (s : ℝ) (z : EuclideanSpace ℝ ι)
    {V : EuclideanSpace ℝ ι → ℂ} (hV : AEStronglyMeasurable V prior)
    {C : ℝ} (hC : 0≤C)
    (hGrowth : ∀ᵐ x ∂prior, ‖V x‖≤C*(1+‖SqrtDiffusion.Channel.posteriorFluctuation prior s z x‖^2))
    {v : EulerTiltParameter ι} (hv : 0<((Complex.exp v.1)^2).re) :
    Integrable (fun x => Complex.exp (channelComplexTiltExponent prior s z v x)*V x)
      (SqrtDiffusion.Channel.posterior prior s z) := by
  let U := SqrtDiffusion.Channel.posteriorFluctuation prior s z
  let r := z-SqrtDiffusion.Channel.posteriorMean prior s z
  have hc : 0<(channelPriorCoefficients r v).1.re := by
    change 0<(((Complex.exp v.1)^2)/2).re
    rw [show (2:ℂ)=((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re]
    positivity
  have hPrior := (hasFDerivAt_priorGaussianIntegral
    (measurable_channelComplexTilt_signal prior s z) hV hC hGrowth hc).1
  change Integrable _ (prior.tilted (fun x => -‖z-Real.exp s • x‖^2/2))
  rw [integrable_tilted_iff (SqrtDiffusion.Channel.integrable_quadraticWeight prior (Real.exp s) z)]
  have heq (x : EuclideanSpace ℝ ι) :
      Real.exp (-‖z-Real.exp s • x‖^2/2) •
        (Complex.exp (channelComplexTiltExponent prior s z v x)*V x)=
      Complex.exp ((-‖r‖^2/2:ℝ):ℂ)*(Complex.exp (priorGaussianForm (U x) (channelPriorCoefficients r v))*V x) := by
    have hU : z-Real.exp s • x=r-U x := by dsimp only [r,U,SqrtDiffusion.Channel.posteriorFluctuation]; abel
    rw [hU,Complex.real_smul,Complex.ofReal_exp,← mul_assoc,← Complex.exp_add,
      show channelComplexTiltExponent prior s z v x=eulerTiltExponent v.1 v.2 r (U x) from rfl,
      priorGaussianForm_channelPriorCoefficients,Complex.exp_add]
    ring
  simp_rw [heq]
  simpa only [smul_eq_mul] using hPrior.const_mul (Complex.exp ((-‖r‖^2/2:ℝ):ℂ))

theorem centeredMoment_eq_factor (s : ℝ) (z : EuclideanSpace ℝ ι)
    (V : EuclideanSpace ℝ ι → ℂ) (v : EulerTiltParameter ι) :
    centeredMoment prior s z V v=centeringFactor prior s z v*
      ∫ x, Complex.exp (channelComplexTiltExponent prior s z v x)*V x
        ∂SqrtDiffusion.Channel.posterior prior s z := by
  simp only [centeredMoment,centeredLikelihood_exp,mul_assoc,integral_const_mul,centeringFactor]

theorem integrable_centeredMoment (s : ℝ) (z : EuclideanSpace ℝ ι)
    {V : EuclideanSpace ℝ ι → ℂ} (hV : AEStronglyMeasurable V prior)
    {C : ℝ} (hC : 0≤C)
    (hGrowth : ∀ᵐ x ∂prior, ‖V x‖≤C*(1+‖SqrtDiffusion.Channel.posteriorFluctuation prior s z x‖^2))
    {v : EulerTiltParameter ι} (hv : 0<((Complex.exp v.1)^2).re) :
    Integrable (fun x => Complex.exp (centeredLikelihood prior s z v x)*V x)
      (SqrtDiffusion.Channel.posterior prior s z) := by
  simp only [centeredLikelihood_exp,mul_assoc]
  exact (integrable_rawMoment prior s z hV hC hGrowth hv).const_mul _

theorem differentiableAt_centeredMoment (s : ℝ) (z : EuclideanSpace ℝ ι)
    {V : EuclideanSpace ℝ ι → ℂ} (hV : AEStronglyMeasurable V prior)
    {C : ℝ} (hC : 0≤C)
    (hGrowth : ∀ᵐ x ∂prior, ‖V x‖≤C*(1+‖SqrtDiffusion.Channel.posteriorFluctuation prior s z x‖^2))
    {v : EulerTiltParameter ι} (hv : 0<((Complex.exp v.1)^2).re) :
    DifferentiableAt ℂ (centeredMoment prior s z V) v := by
  have hf : DifferentiableAt ℂ (centeringFactor prior s z) v := by unfold centeringFactor; fun_prop
  have hRaw := differentiableAt_channelComplexMoment prior s z hV hC hGrowth hv
  have hEq : centeredMoment prior s z V=fun q => centeringFactor prior s z q*
      ∫ x, Complex.exp (channelComplexTiltExponent prior s z q x)*V x
        ∂SqrtDiffusion.Channel.posterior prior s z := funext (centeredMoment_eq_factor prior s z V)
  rw [hEq]
  exact hf.mul hRaw

theorem centered_density_real_posterior (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) :
    SqrtDiffusion.Channel.posterior prior (s+τ) (channelEulerPoint prior s τ z Δ)=
      positiveWeightMeasure (SqrtDiffusion.Channel.posterior prior s z)
        (fun x => (normalizedDensity (SqrtDiffusion.Channel.posterior prior s z)
          (fun y => Complex.exp (centeredLikelihood prior s z (channelComplexRealParameter τ Δ) y)) x).re) := by
  simp_rw [centeredLikelihood_normalized]
  exact posterior_channelComplexTiltDensity_real prior s τ z Δ

end SqrtDiffusion.CurrentMatching.Picard
