import DiffusionLower.Revision20261203.AmbientGaussianJointSmooth
import DiffusionLower.Revision20261203.AmbientGaussianMoments
import SqrtDiffusion.Channel.GaussianIntegrationByParts
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! Pointwise density and log-score identities for actual Gaussian priors.
The convolution identity is first a law identity; continuity upgrades the
resulting density equality from almost everywhere to every spatial point. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal ContDiff
namespace SqrtDiffusion.CurrentMatching.GaussianHeat
open DiffusionLower.Revision20261203

def density (μ : Measure ℝ) (t x : ℝ) : ℝ := ∫ y, gaussianPDFReal y t.toNNReal x ∂μ

theorem density_eq_compact (μ : Measure ℝ) (t x : ℝ) :
    density μ t x = compactHeatDensity μ 1 t x := by simp [density,compactHeatDensity]

theorem continuous_density (μ : Measure ℝ) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t) :
    Continuous (density μ t) := by
  have h : ContDiff ℝ ∞ (fun x => compactHeatDensity μ 1 t x) := by
    rw [← contDiffOn_univ]
    exact (actual_gaussian_heat_joint_smooth μ 1).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ht)
  have he : density μ t = fun x => compactHeatDensity μ 1 t x := funext (density_eq_compact μ t)
  rw [he]
  exact h.continuous

theorem integrable_density_section (μ : Measure ℝ) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun y => gaussianPDFReal y t.toNNReal x) μ := by
  have hW : Integrable (fun y => ambientGaussianWeight t x y) μ := by
    simpa only [one_mul] using ambient_gaussian_weighted_integrable (μ:=μ) ht (integrable_const (1:ℝ)) x
  have he : (fun y => gaussianPDFReal y t.toNNReal x) =
      fun y => (Real.sqrt (2*Real.pi*t))⁻¹*ambientGaussianWeight t x y := by
    funext y
    simp only [gaussianPDFReal,Real.coe_toNNReal _ ht.le,ambientGaussianWeight]
  rw [he]
  exact hW.const_mul _

theorem convolution_density (μ : Measure ℝ) [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 < t) :
    (μ.prod (gaussianReal 0 t.toNNReal)).map (fun p => p.1+p.2) =
      volume.withDensity (fun x => ENNReal.ofReal (density μ t x)) := by
  let f := fun p : ℝ × ℝ => p.1+p.2
  have hf : Measurable f := by fun_prop
  have hφ : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (gaussianPDFReal p.1 t.toNNReal p.2)) := by
    fun_prop
  ext s hs
  rw [Measure.map_apply hf hs,Measure.prod_apply (hf hs),withDensity_apply _ hs]
  have hM (y : ℝ) : gaussianReal 0 t.toNNReal (Prod.mk y ⁻¹' (f ⁻¹' s)) =
      ∫⁻ x in s, ENNReal.ofReal (gaussianPDFReal y t.toNNReal x) := by
    change gaussianReal 0 t.toNNReal ((fun x => y+x) ⁻¹' s) = _
    rw [← Measure.map_apply (show Measurable (fun x : ℝ => y+x) by fun_prop) hs,
      gaussianReal_map_const_add,zero_add,gaussianReal_of_var_ne_zero _ (Real.toNNReal_pos.mpr ht).ne',
      withDensity_apply _ hs]
    rfl
  simp_rw [hM]
  rw [lintegral_lintegral_swap hφ.aemeasurable]
  apply lintegral_congr
  intro x
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_density_section μ ht x)
    (Eventually.of_forall fun y => gaussianPDFReal_nonneg y t.toNNReal x)).symm

theorem density_gaussianReal (m : ℝ) (v : ℝ≥0) {t : ℝ} (ht : 0 < t) :
    density (gaussianReal m v) t = gaussianPDFReal m (v+t.toNNReal) := by
  have hv : v+t.toNNReal ≠ 0 := by
    have ht' : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
    positivity
  have hlaw := convolution_density (gaussianReal m v) ht
  change (gaussianReal m v ∗ gaussianReal 0 t.toNNReal) = _ at hlaw
  rw [gaussianReal_conv_gaussianReal,add_zero,gaussianReal_of_var_ne_zero _ hv] at hlaw
  have hae : (fun x => ENNReal.ofReal (density (gaussianReal m v) t x)) =ᵐ[volume]
      (gaussianPDF m (v+t.toNNReal)) :=
    (withDensity_eq_iff_of_sigmaFinite
      ((continuous_density (gaussianReal m v) ht).measurable.ennreal_ofReal.aemeasurable)
      (measurable_gaussianPDF m _).aemeasurable).mp hlaw.symm
  have hre : density (gaussianReal m v) t =ᵐ[volume] gaussianPDFReal m (v+t.toNNReal) := by
    filter_upwards [hae] with x hx
    apply (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg (fun y => gaussianPDFReal_nonneg y t.toNNReal x))
      (gaussianPDFReal_nonneg m _ x)).mp
    exact hx
  exact Measure.eq_of_ae_eq hre (continuous_density _ ht) (by unfold gaussianPDFReal; fun_prop)

theorem density_gaussianReal_log_derivative (m : ℝ) (v : ℝ≥0) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y => Real.log (density (gaussianReal m v) t y)) ((m-x)/(t+v)) x := by
  rw [density_gaussianReal m v ht]
  have hv : v+t.toNNReal ≠ 0 := by
    have ht' : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
    positivity
  have h := (SqrtDiffusion.Channel.hasDerivAt_gaussianPDFReal m hv x).log
    (gaussianPDFReal_pos m _ x hv).ne'
  apply h.congr_deriv
  rw [mul_div_cancel_right₀ _ (gaussianPDFReal_pos m _ x hv).ne',NNReal.coe_add,Real.coe_toNNReal _ ht.le]
  congr 1 <;> ring

end SqrtDiffusion.CurrentMatching.GaussianHeat
