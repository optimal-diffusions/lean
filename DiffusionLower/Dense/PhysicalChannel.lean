import DiffusionLower.Ambiguity.MixtureDensity
import SqrtDiffusion.Channel.Score
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Physical-variance Gaussian channel dictionary

This module relates the literal physical smoothing definitions in
`DiffusionLower.Model.Basic` to the proved quadratic Gaussian channel.
The prior may be singular. No channel density or Tweedie identity is assumed.
-/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace DiffusionLower.Dense.PhysicalChannel
noncomputable section

variable {d : ℕ}

/-- The physical Gaussian normalization factor. -/
def densityConstant (d : ℕ) (t : ℝ) : ℝ :=
  (Real.sqrt t)⁻¹ ^ d * SqrtDiffusion.Channel.gaussianConstant (Fin d)

theorem densityConstant_pos {t : ℝ} (ht : 0 < t) : 0 < densityConstant d t := by
  unfold densityConstant
  exact mul_pos (pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr ht)) _)
    SqrtDiffusion.Channel.gaussianConstant_pos

theorem gaussianKernel_eq_quadratic {t : ℝ} (ht : 0 < t) (x y : Euc d) :
    gaussianKernel d t (x - y) = densityConstant d t *
      SqrtDiffusion.Channel.quadraticWeight (Real.sqrt t)⁻¹
        ((Real.sqrt t)⁻¹ • x) y := by
  rw [Ambiguity.gaussianKernel_eq_affine ht]
  unfold SqrtDiffusion.Oracle.affineGaussianDensity densityConstant
    SqrtDiffusion.Channel.quadraticWeight
  simp only [Fintype.card_fin, smul_sub]

theorem integrable_gaussianKernel (μ : Measure (Euc d)) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) (x : Euc d) :
    Integrable (fun y => gaussianKernel d t (x - y)) μ := by
  simp_rw [gaussianKernel_eq_quadratic ht]
  exact (SqrtDiffusion.Channel.integrable_quadraticWeight μ _ _).const_mul _

theorem smoothedDensity_eq_quadratic (μ : Measure (Euc d)) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) (x : Euc d) :
    smoothedDensity μ t x = densityConstant d t *
      SqrtDiffusion.Channel.quadraticNormalizer μ (Real.sqrt t)⁻¹
        ((Real.sqrt t)⁻¹ • x) := by
  simp only [smoothedDensity, gaussianKernel_eq_quadratic ht,
    SqrtDiffusion.Channel.quadraticNormalizer, integral_const_mul]

theorem smoothedDensity_pos (μ : Measure (Euc d)) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) (x : Euc d) : 0 < smoothedDensity μ t x := by
  rw [smoothedDensity_eq_quadratic μ ht x]
  exact mul_pos (densityConstant_pos ht)
    (SqrtDiffusion.Channel.quadraticNormalizer_pos μ _ _)

theorem ofReal_smoothedDensity (μ : Measure (Euc d)) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) (x : Euc d) :
    ENNReal.ofReal (smoothedDensity μ t x) =
      ∫⁻ y, ENNReal.ofReal (gaussianKernel d t (x - y)) ∂μ := by
  exact ofReal_integral_eq_lintegral_ofReal (integrable_gaussianKernel μ ht x)
    (Filter.Eventually.of_forall fun y => (gaussianKernel_pos ht _).le)

/-- The density of the actual physical Gaussian-noise experiment. -/
theorem smoothed_eq_withDensity (μ : Measure (Euc d)) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) :
    smoothed μ t = volume.withDensity (fun x => ENNReal.ofReal (smoothedDensity μ t x)) := by
  ext s hs
  rw [smoothed, Measure.map_apply (by fun_prop) hs,
    Measure.prod_apply ((by fun_prop : Measurable (fun p : Euc d × Euc d =>
      p.1 + Real.sqrt t • p.2)) hs), withDensity_apply _ hs]
  calc
    (∫⁻ y, stdGaussian (Euc d) ((Prod.mk y) ⁻¹'
        ((fun p : Euc d × Euc d => p.1 + Real.sqrt t • p.2) ⁻¹' s)) ∂μ)
      = ∫⁻ y, (smoothed (Measure.dirac y) t) s ∂μ := by
          apply lintegral_congr
          intro y
          rw [smoothed_dirac, Measure.map_apply (by fun_prop) hs]
          rfl
    _ = ∫⁻ y, ∫⁻ x in s, ENNReal.ofReal (gaussianKernel d t (x - y)) ∂volume ∂μ := by
      simp_rw [Ambiguity.smoothed_dirac_eq_withDensity ht, withDensity_apply _ hs]
    _ = ∫⁻ x in s, ∫⁻ y, ENNReal.ofReal (gaussianKernel d t (x - y)) ∂μ ∂volume := by
      exact lintegral_lintegral_swap (by unfold gaussianKernel; fun_prop)
    _ = ∫⁻ x in s, ENNReal.ofReal (smoothedDensity μ t x) ∂volume := by
      apply lintegral_congr
      intro x
      exact (ofReal_smoothedDensity μ ht x).symm

theorem measurable_smoothedDensity (μ : Measure (Euc d)) [IsFiniteMeasure μ] :
    Measurable (fun q : Query d => smoothedDensity μ q.1 q.2) := by
  have hm : Measurable (fun p : Query d × Euc d =>
      gaussianKernel d p.1.1 (p.1.2 - p.2)) := by unfold gaussianKernel; fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem lintegral_smoothedDensity (μ : Measure (Euc d)) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) :
    ∫⁻ x, ENNReal.ofReal (smoothedDensity μ t x) ∂volume = 1 := by
  have := isProbabilityMeasure_smoothed μ t
  have h := congrArg (fun ν : Measure (Euc d) => ν Set.univ)
    (smoothed_eq_withDensity μ ht)
  simpa only [measure_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] using h.symm

theorem integrable_smoothedDensity (μ : Measure (Euc d)) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) : Integrable (smoothedDensity μ t) volume := by
  have hm := (measurable_smoothedDensity μ).comp
    (show Measurable (fun x : Euc d => (t, x)) from by fun_prop)
  apply (lintegral_ofReal_ne_top_iff_integrable (μ := (volume : Measure (Euc d)))
    hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (smoothedDensity_pos μ ht x).le)).mp
  change (∫⁻ x, ENNReal.ofReal (smoothedDensity μ t x) ∂volume) ≠ ∞
  rw [lintegral_smoothedDensity μ ht]
  exact ENNReal.one_ne_top

theorem integral_smoothedDensity (μ : Measure (Euc d)) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) : ∫ x, smoothedDensity μ t x ∂volume = 1 := by
  have h := ofReal_integral_eq_lintegral_ofReal (integrable_smoothedDensity μ ht)
    (Filter.Eventually.of_forall fun x => (smoothedDensity_pos μ ht x).le)
  rw [lintegral_smoothedDensity μ ht] at h
  exact ENNReal.ofReal_eq_one.mp h

/-- The conditional law of the original data in physical coordinates. -/
def posterior (μ : Measure (Euc d)) (t : ℝ) (x : Euc d) : Measure (Euc d) :=
  SqrtDiffusion.Channel.quadraticTilt μ (Real.sqrt t)⁻¹ ((Real.sqrt t)⁻¹ • x)

/-- The unscaled conditional mean of the original data. -/
def posteriorMean (μ : Measure (Euc d)) (t : ℝ) (x : Euc d) : Euc d :=
  ∫ y, y ∂posterior μ t x

theorem measurable_posteriorMean (μ : Measure (Euc d)) [IsProbabilityMeasure μ] :
    Measurable (fun q : Query d => posteriorMean μ q.1 q.2) := by
  simp_rw [posteriorMean, posterior, SqrtDiffusion.Channel.quadraticTilt, integral_tilted]
  have hw : Measurable (fun p : Query d × Euc d =>
      Real.exp (-‖(Real.sqrt p.1.1)⁻¹ • p.1.2 - (Real.sqrt p.1.1)⁻¹ • p.2‖ ^ 2 / 2)) := by
    fun_prop
  have hN := (hw.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hI := (hw.div (hN.comp measurable_fst)).smul measurable_snd
  exact hI.stronglyMeasurable.integral_prod_right'.measurable

theorem isProbabilityMeasure_posterior (μ : Measure (Euc d)) [IsProbabilityMeasure μ]
    (t : ℝ) (x : Euc d) : IsProbabilityMeasure (posterior μ t x) :=
  SqrtDiffusion.Channel.isProbabilityMeasure_quadraticTilt μ _ _

theorem posterior_absolutelyContinuous (μ : Measure (Euc d)) [IsProbabilityMeasure μ]
    (t : ℝ) (x : Euc d) : posterior μ t x ≪ μ :=
  SqrtDiffusion.Channel.quadraticTilt_absolutelyContinuous μ _ _

theorem norm_posteriorMean_le (μ : Measure (Euc d)) [IsProbabilityMeasure μ]
    (t : ℝ) (x : Euc d) {R : ℝ} (hR : ∀ᵐ y ∂μ, ‖y‖ ≤ R) :
    ‖posteriorMean μ t x‖ ≤ R := by
  have := isProbabilityMeasure_posterior μ t x
  have hb := (posterior_absolutelyContinuous μ t x).ae_le hR
  have hi : Integrable id (posterior μ t x) :=
    (MemLp.of_bound (p := 2) (by fun_prop) R hb).integrable (by norm_num)
  have h := norm_integral_le_of_norm_le_const hb
  simpa only [posteriorMean, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using h

theorem posterior_eq_withDensity (μ : Measure (Euc d)) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) (x : Euc d) :
    posterior μ t x = μ.withDensity (fun y =>
      ENNReal.ofReal (gaussianKernel d t (x - y) / smoothedDensity μ t x)) := by
  rw [posterior, SqrtDiffusion.Channel.quadraticTilt_eq_withDensity]
  congr 1
  funext y
  rw [gaussianKernel_eq_quadratic ht, smoothedDensity_eq_quadratic μ ht]
  congr 1
  field_simp [(densityConstant_pos (d := d) ht).ne',
    (SqrtDiffusion.Channel.quadraticNormalizer_pos μ (Real.sqrt t)⁻¹
      ((Real.sqrt t)⁻¹ • x)).ne']

theorem hasFDerivAt_smoothedDensity (μ : Measure (Euc d)) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {t : ℝ} (ht : 0 < t) (x : Euc d) :
    HasFDerivAt (smoothedDensity μ t)
      (innerSL ℝ ((smoothedDensity μ t x / t) • (posteriorMean μ t x - x))) x := by
  let a : ℝ := (Real.sqrt t)⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr ht)
  have hea : Real.exp (Real.log a) = a := Real.exp_log ha
  have hf : smoothedDensity μ t = fun z => densityConstant d t *
      SqrtDiffusion.Channel.normalizer μ (Real.log a) (a • z) := by
    funext z
    rw [smoothedDensity_eq_quadratic μ ht]
    simp only [SqrtDiffusion.Channel.normalizer, hea]
    rfl
  have hmean : SqrtDiffusion.Channel.posteriorMean μ (Real.log a) (a • x) =
      a • posteriorMean μ t x := by
    rw [SqrtDiffusion.Channel.posteriorMean_eq_smul_integral]
    simp only [hea, SqrtDiffusion.Channel.posterior,
      SqrtDiffusion.Channel.scaledPosterior_apply]
    rfl
  have h := ((SqrtDiffusion.Channel.hasFDerivAt_normalizer μ hμ (Real.log a) (a • x)).comp x
    ((hasFDerivAt_id x).const_smul a)).const_mul (densityConstant d t)
  change HasFDerivAt (fun z => densityConstant d t *
    SqrtDiffusion.Channel.normalizer μ (Real.log a) (a • z)) _ x at h
  rw [← hf] at h
  convert h using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, real_inner_smul_left,
    real_inner_smul_right, smul_eq_mul, hmean, ← smul_sub]
  rw [hf]
  have hat : a * a = t⁻¹ := by
    dsimp [a]
    rw [← mul_inv_rev, ← pow_two, Real.sq_sqrt ht.le]
  rw [div_eq_mul_inv, ← hat]
  ring

theorem exactScore_eq (μ : Measure (Euc d)) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {t : ℝ} (ht : 0 < t) (x : Euc d) :
    exactScore μ t x = t⁻¹ • (posteriorMean μ t x - x) := by
  have hg : gradient (smoothedDensity μ t) x =
      (smoothedDensity μ t x / t) • (posteriorMean μ t x - x) :=
    HasGradientAt.gradient (hasFDerivAt_smoothedDensity μ hμ ht x)
  rw [exactScore, hg, smul_smul]
  congr 1
  field_simp [(smoothedDensity_pos μ ht x).ne']

end
end DiffusionLower.Dense.PhysicalChannel
