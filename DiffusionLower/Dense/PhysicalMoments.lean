import DiffusionLower.Dense.PhysicalChannel
import SqrtDiffusion.Channel.PhysicalMMSE

/-!
# Actual physical posterior disintegration and noise second moment

The posterior dictionary matches the literal physical quadratic tilt. The
existing observation-transport disintegration then supplies actual joint laws;
no prior second moment or abstract conditional-expectation certificate is used.
-/

namespace DiffusionLower.Dense.PhysicalMoments

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {d : ℕ} (μ : Measure (Euc d)) [IsProbabilityMeasure μ]

/-- The existing measurable kernel represented in physical variance coordinates. -/
noncomputable def posteriorKernel (t : ℝ) : Kernel (Euc d) (Euc d) :=
  SqrtDiffusion.Channel.dataNoisePosterior μ (SqrtDiffusion.Channel.varianceToLogSNR t)

instance posteriorKernel_isMarkov (t : ℝ) : IsMarkovKernel (posteriorKernel μ t) := by
  unfold posteriorKernel
  infer_instance

/-- The source's observation-first joint signal/noise law. -/
noncomputable def joint (t : ℝ) : Measure (Euc d × Euc d) :=
  (μ.prod (stdGaussian (Euc d))).map (fun p => (p.1+Real.sqrt t • p.2,p.1))

/-- The transported kernel is literally the actual physical posterior. -/
theorem posteriorKernel_apply {t : ℝ} (ht : 0 < t) (x : Euc d) :
    posteriorKernel μ t x = PhysicalChannel.posterior μ t x := by
  have he : Real.exp (SqrtDiffusion.Channel.varianceToLogSNR t) = (Real.sqrt t)⁻¹ := by
    rw [← SqrtDiffusion.Channel.exp_neg_varianceToLogSNR ht, Real.exp_neg, inv_inv]
  change SqrtDiffusion.Channel.quadraticTilt μ
    (Real.exp (SqrtDiffusion.Channel.varianceToLogSNR t))
    (Real.exp (SqrtDiffusion.Channel.varianceToLogSNR t) • x) = _
  rw [he]
  rfl

/-- Actual physical posterior disintegration, proved by the existing exact
observation-transport theorem after the literal dictionary above. -/
theorem posterior_disintegration {t : ℝ} (ht : 0 < t) :
    smoothed μ t ⊗ₘ posteriorKernel μ t = joint μ t := by
  exact SqrtDiffusion.Channel.physical_posterior_disintegration μ ht

/-- Nonnegative measurable tests have the actual product-map joint integral. -/
theorem lintegral_posterior {t : ℝ} (ht : 0 < t)
    {F : Euc d × Euc d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, ∫⁻ y, F (x,y) ∂PhysicalChannel.posterior μ t x ∂smoothed μ t) =
      ∫⁻ p, F (p.1+Real.sqrt t • p.2,p.1) ∂μ.prod (stdGaussian (Euc d)) := by
  have := isProbabilityMeasure_smoothed μ t
  simp_rw [← posteriorKernel_apply μ ht]
  rw [← Measure.lintegral_compProd hF, posterior_disintegration μ ht, joint]
  exact lintegral_map hF (by fun_prop)

/-- Joint noise-square integrability needs no moment of the data prior. -/
theorem integrable_noise_square_joint {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : Euc d × Euc d => ‖p.1-p.2‖^2) (joint μ t) := by
  have hG : Integrable (fun g : Euc d => ‖g‖^2) (stdGaussian (Euc d)) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian (Euc d))).integrable_norm_pow'
  have hprod := (hG.comp_snd μ).const_mul t
  rw [joint]
  apply (integrable_map_measure (by fun_prop) (by fun_prop)).2
  simpa only [Function.comp_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg t), mul_pow, Real.sq_sqrt ht.le] using hprod

/-- The joint noise square has exactly the scaled Gaussian second moment. -/
theorem integral_noise_square_joint {t : ℝ} (ht : 0 < t) :
    (∫ p : Euc d × Euc d, ‖p.1-p.2‖^2 ∂joint μ t) = (d : ℝ)*t := by
  rw [joint, integral_map (by fun_prop) (by fun_prop)]
  simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg t), mul_pow, Real.sq_sqrt ht.le]
  rw [integral_const_mul, integral_fun_snd (f := fun g : Euc d => ‖g‖^2),
    SqrtDiffusion.Channel.integral_norm_sq_stdGaussian]
  simp only [Fintype.card_fin, probReal_univ]
  ring

/-- Genuine joint integrability supplies a.e. posterior section integrability. -/
theorem ae_integrable_noise_square_posterior {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂smoothed μ t,
      Integrable (fun y : Euc d => ‖x-y‖^2) (PhysicalChannel.posterior μ t x) := by
  have := isProbabilityMeasure_smoothed μ t
  have hi : Integrable (fun p : Euc d × Euc d => ‖p.1-p.2‖^2)
      (smoothed μ t ⊗ₘ posteriorKernel μ t) := by
    rw [posterior_disintegration μ ht]
    exact integrable_noise_square_joint μ ht
  have h := ((Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi).1
  simpa only [posteriorKernel_apply μ ht] using h

/-- The actual posterior noise-square average is genuinely integrable under the
actual observation law, even for priors with an infinite second moment. -/
theorem integrable_posterior_noise_square {t : ℝ} (ht : 0 < t) :
    Integrable (fun x => ∫ y : Euc d, ‖x-y‖^2 ∂PhysicalChannel.posterior μ t x)
      (smoothed μ t) := by
  have := isProbabilityMeasure_smoothed μ t
  have hi : Integrable (fun p : Euc d × Euc d => ‖p.1-p.2‖^2)
      (smoothed μ t ⊗ₘ posteriorKernel μ t) := by
    rw [posterior_disintegration μ ht]
    exact integrable_noise_square_joint μ ht
  have h := ((Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi).2
  simpa only [Real.norm_eq_abs, abs_pow, abs_norm, posteriorKernel_apply μ ht] using h

/-- The source's exact physical `E‖X-Y‖²=d*t`, with both laws constructed. -/
theorem integral_posterior_noise_square {t : ℝ} (ht : 0 < t) :
    (∫ x, ∫ y : Euc d, ‖x-y‖^2 ∂PhysicalChannel.posterior μ t x ∂smoothed μ t) =
      (d : ℝ)*t := by
  have := isProbabilityMeasure_smoothed μ t
  have hi : Integrable (fun p : Euc d × Euc d => ‖p.1-p.2‖^2)
      (smoothed μ t ⊗ₘ posteriorKernel μ t) := by
    rw [posterior_disintegration μ ht]
    exact integrable_noise_square_joint μ ht
  have he := Measure.integral_compProd hi
  simp_rw [posteriorKernel_apply μ ht] at he
  rw [posterior_disintegration μ ht, integral_noise_square_joint μ ht] at he
  exact he.symm

/-- Genuine density-weighted integrability, before applying real integral algebra. -/
theorem integrable_density_mul_posterior_noise_square {t : ℝ} (ht : 0 < t) :
    Integrable (fun x => smoothedDensity μ t x *
      ∫ y : Euc d, ‖x-y‖^2 ∂PhysicalChannel.posterior μ t x) volume := by
  have hd : Measurable (fun x : Euc d => ENNReal.ofReal (smoothedDensity μ t x)) :=
    ((PhysicalChannel.measurable_smoothedDensity μ).comp
      (show Measurable (fun x : Euc d => (t,x)) from by fun_prop)).ennreal_ofReal
  have hi := integrable_posterior_noise_square μ ht
  rw [PhysicalChannel.smoothed_eq_withDensity μ ht] at hi
  have h := (integrable_withDensity_iff_integrable_smul' hd
    (.of_forall (fun _ => ENNReal.ofReal_lt_top))).mp hi
  simpa only [ENNReal.toReal_ofReal (PhysicalChannel.smoothedDensity_pos μ ht _).le,
    smul_eq_mul] using h

/-- The same actual noise moment in the source's Lebesgue-density notation. -/
theorem integral_density_mul_posterior_noise_square {t : ℝ} (ht : 0 < t) :
    (∫ x, smoothedDensity μ t x *
      (∫ y : Euc d, ‖x-y‖^2 ∂PhysicalChannel.posterior μ t x) ∂volume) = (d : ℝ)*t := by
  have hd : Measurable (fun x : Euc d => ENNReal.ofReal (smoothedDensity μ t x)) :=
    ((PhysicalChannel.measurable_smoothedDensity μ).comp
      (show Measurable (fun x : Euc d => (t,x)) from by fun_prop)).ennreal_ofReal
  have h := integral_posterior_noise_square μ ht
  rw [PhysicalChannel.smoothed_eq_withDensity μ ht,
    integral_withDensity_eq_integral_toReal_smul hd
      (.of_forall (fun _ => ENNReal.ofReal_lt_top))] at h
  simpa only [ENNReal.toReal_ofReal (PhysicalChannel.smoothedDensity_pos μ ht _).le,
    smul_eq_mul] using h

end DiffusionLower.Dense.PhysicalMoments
