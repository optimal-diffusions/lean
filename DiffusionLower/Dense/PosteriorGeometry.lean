import DiffusionLower.Dense.Oracle
import DiffusionLower.Cloud.CondPoincare
import DiffusionLower.Cloud.Posterior
import Mathlib.Probability.Moments.Variance

/-!
# Smooth posterior Poincaré tests and the actual information cutoff

Source: the posterior-centering step of `lem:dense-loss`.
The ball-conditioned Gaussian theorem is extended to globally smooth tests
using an actual compact bump. No bounded-gradient or Poincaré conclusion is
assumed for the functions to which it is applied.
-/

open MeasureTheory ProbabilityTheory InnerProductSpace Filter Metric
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Topology ContDiff

namespace DiffusionLower.Dense
noncomputable section

private def geometryBump (m : ℕ) (R : ℝ) (hR : 0 < R) : ContDiffBump (0 : Euc m) :=
  { rIn := R + 1, rOut := R + 2, rIn_pos := by linarith, rIn_lt_rOut := by linarith }

/-- Smooth tests and their gradients agree with an actual compact test near the ball. -/
theorem exists_ball_test {m : ℕ} {R : ℝ} (hR : 0 < R) {f : Euc m → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    ∃ g : Euc m → ℝ, OAI.LeanBlast.KLS.IsTestFunction g ∧
      (∀ y ∈ closedBall (0 : Euc m) R, g y = f y) ∧
      (∀ y ∈ closedBall (0 : Euc m) R, gradient g y = gradient f y) := by
  let χ := geometryBump m R hR
  let g : Euc m → ℝ := fun y => f y * χ y
  have htest : OAI.LeanBlast.KLS.IsTestFunction g :=
    ⟨hf.mul χ.contDiff, HasCompactSupport.mul_left χ.hasCompactSupport⟩
  have heq (y : Euc m) (hy : y ∈ closedBall (0 : Euc m) R) :
      g =ᶠ[𝓝 y] f := by
    have hmem : y ∈ ball (0 : Euc m) χ.rIn := by
      simp only [mem_closedBall, dist_zero_right] at hy
      change ‖y - 0‖ < R + 1
      simp only [sub_zero]
      linarith
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hmem] with z hz
    simp [g, hz]
  exact ⟨g, htest, fun y hy => (heq y hy).eq_of_nhds,
    fun y hy => (heq y hy).gradient_eq⟩

/-- Every smooth scalar test has genuine second moments on the conditioned ball. -/
theorem memLp_smooth_ballCond {m : ℕ} {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    (c : Euc m) {f : Euc m → ℝ} (hf : ContDiff ℝ ∞ f) :
    MemLp f 2 (Cloud.ballCond c σ R) := by
  have := Cloud.isProbabilityMeasure_ballCond hσ hR c
  obtain ⟨g, hg, heq, _⟩ := exists_ball_test hR hf
  obtain ⟨B, hB⟩ := hg.2.exists_bound_of_continuous hg.continuous
  have hae : ∀ᵐ y ∂Cloud.ballCond c σ R, y ∈ closedBall (0 : Euc m) R :=
    ProbabilityTheory.ae_cond_mem measurableSet_closedBall
  apply MemLp.of_bound hf.continuous.measurable.aestronglyMeasurable B
  filter_upwards [hae] with y hy
  rw [← heq y hy]
  exact hB y

theorem integrable_gradient_sq_smooth_ballCond {m : ℕ} {σ R : ℝ}
    (hσ : 0 < σ) (hR : 0 < R) (c : Euc m) {f : Euc m → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    Integrable (fun y => ‖gradient f y‖ ^ 2) (Cloud.ballCond c σ R) := by
  have := Cloud.isProbabilityMeasure_ballCond hσ hR c
  obtain ⟨g, hg, _, hgrad⟩ := exists_ball_test hR hf
  apply (hg.integrable_gradient_sq _).congr
  have hae : ∀ᵐ y ∂Cloud.ballCond c σ R, y ∈ closedBall (0 : Euc m) R :=
    ProbabilityTheory.ae_cond_mem measurableSet_closedBall
  filter_upwards [hae] with y hy
  rw [hgrad y hy]

/-- The compact-test Poincaré theorem extended to every globally smooth test. -/
theorem variance_le_ballCond_smooth {m : ℕ} {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    (c : Euc m) {f : Euc m → ℝ} (hf : ContDiff ℝ ∞ f) :
    OAI.LeanBlast.KLS.variance (Cloud.ballCond c σ R) f ≤ σ ^ 2 *
      OAI.LeanBlast.KLS.dirichletEnergy (Cloud.ballCond c σ R) f := by
  have := Cloud.isProbabilityMeasure_ballCond hσ hR c
  have _hf2 := memLp_smooth_ballCond hσ hR c hf
  have _hgrad := integrable_gradient_sq_smooth_ballCond hσ hR c hf
  obtain ⟨g, hg, heq, hgrad⟩ := exists_ball_test hR hf
  have hae : ∀ᵐ y ∂Cloud.ballCond c σ R, y ∈ closedBall (0 : Euc m) R :=
    ProbabilityTheory.ae_cond_mem measurableSet_closedBall
  have heqa : g =ᵐ[Cloud.ballCond c σ R] f := by
    filter_upwards [hae] with y hy
    exact heq y hy
  have hmean : (∫ y, g y ∂Cloud.ballCond c σ R) = ∫ y, f y ∂Cloud.ballCond c σ R :=
    integral_congr_ae heqa
  have hvar : OAI.LeanBlast.KLS.variance (Cloud.ballCond c σ R) g =
      OAI.LeanBlast.KLS.variance (Cloud.ballCond c σ R) f := by
    unfold OAI.LeanBlast.KLS.variance OAI.LeanBlast.KLS.expectation
    rw [hmean]
    apply integral_congr_ae
    filter_upwards [heqa] with y hy
    rw [hy]
  have hdir : OAI.LeanBlast.KLS.dirichletEnergy (Cloud.ballCond c σ R) g =
      OAI.LeanBlast.KLS.dirichletEnergy (Cloud.ballCond c σ R) f := by
    apply integral_congr_ae
    filter_upwards [hae] with y hy
    rw [hgrad y hy]
  have h := Cloud.variance_le_ballCond hσ hR c hg
  rwa [hvar, hdir] at h

/-- The external KLS variance is exactly Mathlib's real variance. -/
theorem mathlib_variance_eq_KLS {m : ℕ} (μ : Measure (Euc m)) {f : Euc m → ℝ}
    (hf : AEMeasurable f μ) :
    ProbabilityTheory.variance f μ = OAI.LeanBlast.KLS.variance μ f := by
  rw [ProbabilityTheory.variance_eq_integral hf]
  rfl

theorem mathlib_variance_le_ballCond_smooth {m : ℕ} {σ R : ℝ}
    (hσ : 0 < σ) (hR : 0 < R) (c : Euc m) {f : Euc m → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    ProbabilityTheory.variance f (Cloud.ballCond c σ R) ≤
      σ ^ 2 * ∫ y, ‖gradient f y‖ ^ 2 ∂Cloud.ballCond c σ R := by
  rw [mathlib_variance_eq_KLS _ hf.continuous.measurable.aemeasurable]
  exact variance_le_ballCond_smooth hσ hR c hf

/-- The actual information variable at a fixed query. -/
def information (m : ℕ) (t : ℝ) (x y : Euc m) : ℝ :=
  Real.log (gaussianKernel m t (x - y) / referenceDensity m t x)

/-- The actual total suppressed fraction as a function of the posterior data. -/
def informationSuppression (m : ℕ) (K t : ℝ) (x y : Euc m) : ℝ :=
  removedFraction m K (information m t x y)

theorem contDiff_information (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) (x : Euc m) :
    ContDiff ℝ ∞ (information m t x) := by
  have hk : ContDiff ℝ ∞ (fun y : Euc m => gaussianKernel m t (x - y)) := by
    unfold gaussianKernel
    have hc : ContDiff ℝ ∞ (fun y : Euc m => x - y) := contDiff_const.sub contDiff_id
    exact contDiff_const.mul
      (((hc.norm_sq (𝕜 := ℝ)).neg.div_const (2 * t)).exp)
  exact (hk.div_const _).log (fun y =>
    (div_pos (gaussianKernel_pos ht _) (referenceDensity_pos hm ht x)).ne')

theorem contDiff_removedFraction (m : ℕ) (K : ℝ) : ContDiff ℝ ∞ (removedFraction m K) := by
  apply ContDiff.sum
  intro i _
  exact contDiff_const.sub (contDiff_cutoff.comp (Real.contDiff_exp.div_const _))

theorem contDiff_informationSuppression (hm : 1 ≤ m) (K : ℝ) {t : ℝ}
    (ht : 0 < t) (x : Euc m) : ContDiff ℝ ∞ (informationSuppression m K t x) :=
  (contDiff_removedFraction m K).comp (contDiff_information hm ht x)

theorem hasGradientAt_information (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (x y : Euc m) : HasGradientAt (information m t x) (t⁻¹ • (x - y)) y := by
  have hk : 0 < smoothedDensity (Measure.dirac x) t y := by
    rw [smoothedDensity_dirac]
    exact gaussianKernel_pos ht _
  have hd := ((hasFDerivAt_smoothedDensity_dirac ht x y).log hk.ne').sub_const
    (Real.log (referenceDensity m t x))
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hd using 1
  · funext z
    rw [information, Real.log_div (gaussianKernel_pos ht _).ne'
      (referenceDensity_pos hm ht x).ne', smoothedDensity_dirac]
    unfold gaussianKernel
    rw [norm_sub_rev]
  · simp only [smoothedDensity_dirac, map_smul, smul_smul,
      ← mul_assoc, inv_mul_cancel₀ (gaussianKernel_pos ht (y - x)).ne', one_mul]

theorem gradient_information (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) (x y : Euc m) :
    gradient (information m t x) y = t⁻¹ • (x - y) :=
  (hasGradientAt_information hm ht x y).gradient

theorem hasGradientAt_informationSuppression (hm : 1 ≤ m) (K : ℝ)
    {t : ℝ} (ht : 0 < t) (x y : Euc m) :
    HasGradientAt (informationSuppression m K t x)
      (deriv (removedFraction m K) (information m t x y) • (t⁻¹ • (x - y))) y := by
  have h := ((hasDerivAt_removedFraction m K (information m t x y)).hasFDerivAt.comp y
    (hasGradientAt_information hm ht x y).hasFDerivAt)
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h using 1
  · rfl
  · rw [(hasDerivAt_removedFraction m K (information m t x y)).deriv]
    ext v
    simp only [map_smul, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring

theorem gradient_informationSuppression (hm : 1 ≤ m) (K : ℝ)
    {t : ℝ} (ht : 0 < t) (x y : Euc m) :
    gradient (informationSuppression m K t x) y =
      deriv (removedFraction m K) (information m t x y) • (t⁻¹ • (x - y)) :=
  (hasGradientAt_informationSuppression hm K ht x y).gradient

/-- One absolute constant bounds the actual cutoff gradient in every dimension. -/
theorem exists_informationSuppression_gradient_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (K t : ℝ), 0 < K → 0 < t →
      ∀ x y : Euc m, ‖gradient (informationSuppression m K t x) y‖ ^ 2 ≤
        C ^ 2 * ‖x - y‖ ^ 2 / t ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_deriv_removedFraction
  refine ⟨C, hC0, fun m hm K t hK ht x y => ?_⟩
  rw [gradient_informationSuppression hm K ht x y, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), mul_pow, mul_pow,
    inv_pow]
  have hs := mul_le_mul_of_nonneg_right
    (sq_le_sq₀ (abs_nonneg _) hC0 |>.mpr (hC m K hK (information m t x y)))
    (show 0 ≤ (t ^ 2)⁻¹ * ‖x - y‖ ^ 2 by positivity)
  convert hs using 1
  simp only [div_eq_mul_inv]
  ring

/-- Exact dictionary between the two physical posterior definitions. -/
theorem physicalPosterior_eq_cloud (_hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) (x : Euc m) :
    PhysicalChannel.posterior (Cloud.reference m) t x = Cloud.posterior m t x := by
  unfold PhysicalChannel.posterior SqrtDiffusion.Channel.quadraticTilt Cloud.posterior
  congr 1
  funext y
  rw [← smul_sub, norm_smul]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt ht.le]
  field_simp

theorem referencePosterior_eq_ballCond (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) (x : Euc m) :
    PhysicalChannel.posterior (Cloud.reference m) t x =
      Cloud.ballCond (Cloud.postCenter t x) (Cloud.postScale t) (3 * Real.sqrt m) := by
  rw [physicalPosterior_eq_cloud hm ht, Cloud.posterior_eq_ballCond ht hm]

private theorem publicRadius_pos {m : ℕ} (hm : 1 ≤ m) : (0 : ℝ) < 3 * Real.sqrt m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  exact mul_pos (by norm_num) (Real.sqrt_pos.mpr hm')

theorem memLp_smooth_referencePosterior (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (x : Euc m) {f : Euc m → ℝ} (hf : ContDiff ℝ ∞ f) :
    MemLp f 2 (PhysicalChannel.posterior (Cloud.reference m) t x) := by
  rw [referencePosterior_eq_ballCond hm ht]
  exact memLp_smooth_ballCond (Cloud.postScale_pos ht) (publicRadius_pos hm) _ hf

theorem integrable_gradient_sq_referencePosterior (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (x : Euc m) {f : Euc m → ℝ} (hf : ContDiff ℝ ∞ f) :
    Integrable (fun y => ‖gradient f y‖ ^ 2)
      (PhysicalChannel.posterior (Cloud.reference m) t x) := by
  rw [referencePosterior_eq_ballCond hm ht]
  exact integrable_gradient_sq_smooth_ballCond (Cloud.postScale_pos ht) (publicRadius_pos hm) _ hf

/-- The actual reference posterior's Poincaré bound, in Mathlib's variance convention. -/
theorem variance_le_referencePosterior (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (x : Euc m) {f : Euc m → ℝ} (hf : ContDiff ℝ ∞ f) :
    ProbabilityTheory.variance f (PhysicalChannel.posterior (Cloud.reference m) t x) ≤
      (t / (1 + t)) * ∫ y, ‖gradient f y‖ ^ 2
        ∂PhysicalChannel.posterior (Cloud.reference m) t x := by
  rw [referencePosterior_eq_ballCond hm ht]
  have h := mathlib_variance_le_ballCond_smooth
    (Cloud.postScale_pos ht) (publicRadius_pos hm) (Cloud.postCenter t x) hf
  rwa [Cloud.postScale_sq ht] at h

/-- The actual reference posterior covariance bound, with no extra moment assumption. -/
theorem covariance_le_referencePosterior (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (x v : Euc m) :
    ProbabilityTheory.variance (fun y => inner ℝ v y)
      (PhysicalChannel.posterior (Cloud.reference m) t x) ≤ (t / (1 + t)) * ‖v‖ ^ 2 := by
  rw [referencePosterior_eq_ballCond hm ht,
    mathlib_variance_eq_KLS _ (by fun_prop)]
  have h := Cloud.covariance_le_ballCond
    (Cloud.postScale_pos ht) (publicRadius_pos hm) (Cloud.postCenter t x) v
  rwa [Cloud.postScale_sq ht] at h

theorem memLp_id_referencePosterior (hm : 1 ≤ m) (t : ℝ) (x : Euc m) :
    MemLp id 2 (PhysicalChannel.posterior (Cloud.reference m) t x) := by
  have := Cloud.isProbabilityMeasure_reference hm
  have := PhysicalChannel.isProbabilityMeasure_posterior (Cloud.reference m) t x
  exact MemLp.of_bound (by fun_prop) (3 * Real.sqrt m)
    ((PhysicalChannel.posterior_absolutelyContinuous (Cloud.reference m) t x).ae_le
      (ae_norm_reference_le m))

/-- Exact centering under the actual posterior, with its first moment proved finite. -/
theorem integral_centered_referencePosterior (hm : 1 ≤ m) (t : ℝ) (x : Euc m) :
    (∫ y, y - referenceMean m t x ∂PhysicalChannel.posterior (Cloud.reference m) t x) = 0 := by
  have := Cloud.isProbabilityMeasure_reference hm
  have := PhysicalChannel.isProbabilityMeasure_posterior (Cloud.reference m) t x
  have hi := (memLp_id_referencePosterior hm t x).integrable (by norm_num)
  change Integrable (fun y : Euc m => y) (PhysicalChannel.posterior (Cloud.reference m) t x) at hi
  rw [integral_sub hi (integrable_const _)]
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
    referenceMean, PhysicalChannel.posteriorMean, sub_self]

end
end DiffusionLower.Dense
