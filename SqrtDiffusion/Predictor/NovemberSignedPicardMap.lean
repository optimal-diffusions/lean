import SqrtDiffusion.Predictor.NovemberPicardTwoStart
import SqrtDiffusion.Predictor.NovemberPicardReal
import SqrtDiffusion.Predictor.NovemberFiniteTransportInjective
import SqrtDiffusion.Predictor.NovemberFiniteTransportArea
import SqrtDiffusion.Predictor.NovemberRetainedMeasurable
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! The signed finite-iterate map, near/far injectivity, and genuine
Jacobian area on the unnormalized start law. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Posterior
open scoped ENNReal
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "CF" => EuclideanSpace ℂ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def picardImagPart : CF →L[ℝ] E :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun i =>
      Complex.imCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ))

def picardSignedPart (σ : ℝ) : CF →L[ℝ] E := picardRealPart + σ • picardImagPart

theorem norm_picardRealPart_apply_le (u : CF) : ‖picardRealPart u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  change (u i).re^2 ≤ ‖u i‖^2
  simpa only [sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (u i)) 2

theorem norm_picardImagPart_apply_le (u : CF) : ‖picardImagPart u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  change (u i).im^2 ≤ ‖u i‖^2
  simpa only [sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (u i)) 2

theorem norm_picardSignedPart_le (σ : ℝ) (hσ : |σ| ≤ 1) (u : CF) :
    ‖picardSignedPart σ u‖ ≤ 2*‖u‖ := by
  change ‖picardRealPart u+σ • picardImagPart u‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,two_mul]
  exact add_le_add (norm_picardRealPart_apply_le u)
    ((mul_le_mul hσ (norm_picardImagPart_apply_le u) (norm_nonneg _) zero_le_one)
      |>.trans_eq (one_mul _))

def signedPicardDisplacement (s : ℝ) (t : ℂ) (σ : ℝ) (n : ℕ) (z : E) : E :=
  picardSignedPart σ (Complex.exp t • centeredPicardIterate prior s z n t)

/-- The source map with general positive drift and a signed perturbation
multiplier. The observation term depending on the latent signal is a
constant translation in the start variable. -/
def signedPicardStartMap (s : ℝ) (t : ℂ) (σ drift pert : ℝ) (n : ℕ) (z : E) : E :=
  z + drift • Channel.posteriorMean prior s z +
    pert • signedPicardDisplacement prior s t σ n z

def signedPicardObservationMap (s : ℝ) (t : ℂ) (σ drift pert : ℝ)
    (n : ℕ) (y z : E) : E :=
  signedPicardStartMap prior s t σ drift pert n z-(1+drift) • (Real.exp s • y)

theorem measurable_signedPicardObservationMap (s : ℝ) (t : ℂ) (σ drift pert : ℝ) (n : ℕ) :
    Measurable (fun q : E × E =>
      signedPicardObservationMap prior s t σ drift pert n q.1 q.2) := by
  have hP := (measurable_centeredPicardIterate prior s n).comp
    ((measurable_snd : Measurable (Prod.snd : E × E → E)).prodMk
      (measurable_const (a := t)))
  have hM := (SqrtDiffusion.Oracle.measurable_posteriorMean prior).comp
    ((measurable_const (a := s)).prodMk (measurable_snd : Measurable (Prod.snd : E × E → E)))
  have hD := (picardSignedPart (ι := ι) σ).continuous.measurable.comp
    ((measurable_const (a := Complex.exp t)).smul hP)
  unfold signedPicardObservationMap signedPicardStartMap signedPicardDisplacement
  exact (((measurable_snd.add ((measurable_const (a := drift)).smul hM)).add
      ((measurable_const (a := pert)).smul hD)).sub
      ((measurable_const (a := (1+drift))).smul
        ((measurable_const (a := Real.exp s)).smul measurable_fst)))

/-- Once the actual near-start secant and the size estimate are supplied,
the two signed maps are injective on the retained set; no segment of
starts or global smallness of the posterior mean derivative is needed. -/
theorem injOn_signedPicardObservationMap (s : ℝ) (t : ℂ) (σ drift pert : ℝ) (n : ℕ)
    (R : Set E) (y : E) (hσ : |σ| ≤ 1) (hp : MemLp id 2 prior)
    {A L cutoff ε : ℝ} (_hA : 0 ≤ A) (_hL : 0 ≤ L) (_hc : 0 ≤ cutoff)
    (hDrift : 0 ≤ drift) (hε₀ : 0 ≤ ε) (hε : ε < 1)
    (hNearBudget : |pert| * (2*‖Complex.exp t‖)*(L*‖t‖) ≤ ε)
    (hFarBudget : |pert| * (2*‖Complex.exp t‖)*(2*A*‖t‖) ≤ ε*(drift*cutoff))
    (hSize : ∀ z ∈ R, ‖centeredPicardIterate prior s z n t‖ ≤ A*‖t‖)
    (hPair : ∀ z₀ ∈ R, ∀ z₁ ∈ R,
      ‖Channel.posteriorMean prior s z₁-Channel.posteriorMean prior s z₀‖ ≤ cutoff →
      ‖centeredPicardIterate prior s z₁ n t-centeredPicardIterate prior s z₀ n t‖ ≤
        L*‖t‖*‖z₁-z₀‖) :
    InjOn (signedPicardObservationMap prior s t σ drift pert n y) R := by
  let m := Channel.posteriorMean prior s
  let b := fun z => pert • signedPicardDisplacement prior s t σ n z
  let c := -((1+drift) • (Real.exp s • y))
  have he : signedPicardObservationMap prior s t σ drift pert n y =
      fun z => z+drift • m z+b z+c := by
    funext z
    simp only [signedPicardObservationMap,signedPicardStartMap,b,c,m,sub_eq_add_neg]
  have hdiff (x y : E) : ‖b y-b x‖ ≤
      |pert| * (2*‖Complex.exp t‖)*
        ‖centeredPicardIterate prior s y n t-centeredPicardIterate prior s x n t‖ := by
    simp only [b,← smul_sub,signedPicardDisplacement,← map_sub]
    rw [norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (norm_picardSignedPart_le σ hσ _) (abs_nonneg _)).trans_eq ?_
    rw [norm_smul]
    ring
  rw [he]
  apply injOn_signed_finiteTransport R m b c drift cutoff ε hDrift hε hε₀
    (fun z₀ _ z₁ _ => channelPosteriorMean_monotone prior hp s z₀ z₁)
  · intro z₀ h₀ z₁ h₁ h
    refine (hdiff z₀ z₁).trans ?_
    refine (mul_le_mul_of_nonneg_left (hPair z₀ h₀ z₁ h₁ h) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hNearBudget (norm_nonneg _)
  · intro z₀ h₀ z₁ h₁ h
    refine (hdiff z₀ z₁).trans ?_
    have hsum : ‖centeredPicardIterate prior s z₁ n t-centeredPicardIterate prior s z₀ n t‖ ≤
        2*A*‖t‖ :=
      (norm_sub_le _ _).trans ((add_le_add (hSize z₁ h₁) (hSize z₀ h₀)).trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans
      (hFarBudget.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h.le hDrift) hε₀))

/-- The derivative of a signed Picard start map, before the latent
translation, is the identity plus the covariance drift and the signed
real projection of the genuine Picard Jacobian. -/
theorem hasFDerivAt_signedPicardStartMap (s : ℝ) (t : ℂ) (σ drift pert : ℝ)
    (n : ℕ) (z : E) (hp : MemLp id 2 prior)
    {D : E →L[ℝ] CF} (hP : HasFDerivAt (fun x => centeredPicardIterate prior s x n t) D z) :
    HasFDerivAt (signedPicardStartMap prior s t σ drift pert n)
      (ContinuousLinearMap.id ℝ E+drift • Channel.posteriorCovariance prior s z+
        pert • ((picardSignedPart σ).comp (Complex.exp t • D))) z := by
  have hM := (Channel.hasFDerivAt_posteriorMean prior hp s z).const_smul drift
  have hI := (hasFDerivAt_id z).add hM
  have hC := (picardSignedPart (ι := ι) σ).hasFDerivAt.comp z (hP.const_smul (Complex.exp t))
  exact hI.add (hC.const_smul pert)

/-- Borel Jacobian and unnormalized area for the actual signed maps. The
Jacobian is the derivative of the start map; the latent-signal term is a
constant in that variable. -/
theorem signedPicard_joint_area_le_one (s : ℝ) (t : ℂ) (σ drift pert : ℝ)
    (n : ℕ) (R : Set E) (hR : MeasurableSet R)
    (hD : ∀ z ∈ R, DifferentiableAt ℝ (signedPicardStartMap prior s t σ drift pert n) z)
    (hInj : ∀ y, InjOn (signedPicardObservationMap prior s t σ drift pert n y) R) :
    let J := fderiv ℝ (signedPicardStartMap prior s t σ drift pert n)
    (∫⁻ q in Prod.snd ⁻¹' R, (ENNReal.ofReal |(J q.2).det| *
      ENNReal.ofReal (transportGaussianDensity (signedPicardObservationMap prior s t σ drift pert n q.1 q.2))) /
      ENNReal.ofReal (transportGaussianDensity (q.2-Real.exp s • q.1))
      ∂(prior.prod (ProbabilityTheory.stdGaussian E)).map
        (fun q => (q.1,Real.exp s • q.1+q.2))) ≤ 1 := by
  dsimp only
  refine gaussian_joint_area_le_one prior (Real.exp s) R hR
    (signedPicardObservationMap prior s t σ drift pert n)
    (fun _ => fderiv ℝ (signedPicardStartMap prior s t σ drift pert n)) ?_ hInj ?_
  · intro y z hz
    exact ((hD z hz).hasFDerivAt.sub_const ((1+drift) • (Real.exp s • y))).hasFDerivWithinAt
  · have hder : Measurable (fun q : E × E =>
        fderiv ℝ (signedPicardStartMap prior s t σ drift pert n) q.2) :=
      (measurable_fderiv (𝕜 := ℝ) (f := signedPicardStartMap prior s t σ drift pert n)).comp
        measurable_snd
    have hJ := (ContinuousLinearMap.continuous_det.measurable.comp hder).norm.ennreal_ofReal
    have hG : Measurable (transportGaussianDensity : E → ℝ) := by
      unfold transportGaussianDensity
      fun_prop
    rw [show (fun q : E × E =>
        ENNReal.ofReal |(fderiv ℝ (signedPicardStartMap prior s t σ drift pert n) q.2).det| *
          ENNReal.ofReal (transportGaussianDensity
            (signedPicardObservationMap prior s t σ drift pert n q.1 q.2))) =
      (fun q : E × E =>
        ENNReal.ofReal ‖(fderiv ℝ (signedPicardStartMap prior s t σ drift pert n) q.2).det‖) *
      (fun q : E × E => ENNReal.ofReal (transportGaussianDensity
        (signedPicardObservationMap prior s t σ drift pert n q.1 q.2))) by
          funext q
          rw [Pi.mul_apply,Real.norm_eq_abs]]
    exact hJ.mul ((hG.comp (measurable_signedPicardObservationMap prior s t σ drift pert n)).ennreal_ofReal)

end SqrtDiffusion.Predictor.NovemberCausal
