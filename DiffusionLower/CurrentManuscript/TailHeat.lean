import DiffusionLower.CurrentManuscript.TailMeanOrder
import DiffusionLower.Revision20261203.AmbientGaussianMoments

/-! Actual normalized Gaussian convolution moments for the current compact scalar laws. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

namespace DiffusionLower.CurrentManuscript
open Revision20261203

def tailHeatMoment (μ : Measure ℝ) (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Real.sqrt (2*Real.pi*t))⁻¹ * ambientGaussianMoment μ t f x

theorem tailHeatMoment_hasDerivAt {μ : Measure ℝ} {f : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hf : Integrable f μ) (hyf : Integrable (fun y => y*f y) μ) (x : ℝ) :
    HasDerivAt (tailHeatMoment μ t f)
      ((-x/t)*tailHeatMoment μ t f x+(1/t)*tailHeatMoment μ t (fun y => y*f y) x) x := by
  exact ((ambient_gaussian_moment_hasDerivAt ht hf hyf x).const_mul
    (Real.sqrt (2*Real.pi*t))⁻¹).congr_deriv (by unfold tailHeatMoment; ring)

theorem compactHeatDensity_eq_tailHeatMoment (μ : Measure ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    compactHeatDensity μ 1 t x = tailHeatMoment μ t (fun _ => 1) x := by
  unfold compactHeatDensity tailHeatMoment ambientGaussianMoment
  simp only [Real.sqrt_one,one_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [gaussianPDFReal,Real.coe_toNNReal _ ht.le,ambientGaussianWeight]

theorem tailHeatMoment_core {a R ell t x : ℝ} (haR : a < R) (hell : 0 < ell)
    {f : ℝ → ℝ} (hf : Continuous f) :
    tailHeatMoment (tailCoreLaw a R ell) t f x =
      (Real.sqrt (2*Real.pi*t))⁻¹ *
        ∫ y in a..R, tailGaussianLikelihood t x y*tailCoreDensity a R ell y*f y := by
  have hF : Continuous (fun y => f y*ambientGaussianWeight t x y) :=
    hf.mul (by unfold ambientGaussianWeight; fun_prop)
  unfold tailHeatMoment ambientGaussianMoment
  rw [(tailCoreLaw_integral haR hell hF).2]
  congr 1
  apply intervalIntegral.integral_congr
  intro y _
  change tailCoreDensity a R ell y*(f y*tailGaussianLikelihood t x y) = _
  ring

theorem tailHeatMoment_tail {a R t x : ℝ} (ha : 0 < a) (haR : a < R)
    {f : ℝ → ℝ} (hf : Continuous f) :
    tailHeatMoment (tailReciprocalLaw a R) t f x =
      (Real.sqrt (2*Real.pi*t))⁻¹ *
        ∫ y in a..R, tailGaussianLikelihood t x y*((Real.log (R/a))⁻¹/y)*f y := by
  have hJ : 0 ≤ (Real.log (R/a))⁻¹ := inv_nonneg.mpr
    (Real.log_pos ((one_lt_div ha).mpr haR)).le
  have hF : Continuous (fun y => f y*ambientGaussianWeight t x y) :=
    hf.mul (by unfold ambientGaussianWeight; fun_prop)
  unfold tailHeatMoment ambientGaussianMoment tailReciprocalLaw
  rw [(compact_tail_prior_integral ha haR.le hJ hF).2,← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro y _
  change (Real.log (R/a))⁻¹*((f y*tailGaussianLikelihood t x y)/y) = _
  ring

theorem tailHeatMoment_mixture {a R ell β w t x : ℝ}
    (ha : 0 < a) (haR : a < R) (hell : 0 < ell) (hβ : 0 ≤ β) (hβ' : β ≤ 1/4)
    (hw : 1 ≤ w) (hw' : w ≤ 2) {f : ℝ → ℝ} (hf : Continuous f) :
    tailHeatMoment (currentTailScalarLaw a R ell β w) t f x =
      (1-w*β)*tailHeatMoment (tailCoreLaw a R ell) t f x+
        w*β*tailHeatMoment (tailReciprocalLaw a R) t f x := by
  have hF : Continuous (fun y => f y*ambientGaussianWeight t x y) :=
    hf.mul (by unfold ambientGaussianWeight; fun_prop)
  unfold tailHeatMoment ambientGaussianMoment
  rw [(currentTailScalarLaw_integral ha haR hell hβ hβ' hw hw' hF).2]
  rw [(tailCoreLaw_integral haR hell hF).2]
  unfold tailReciprocalLaw
  rw [(compact_tail_prior_integral ha haR.le
    (inv_nonneg.mpr (Real.log_pos ((one_lt_div ha).mpr haR)).le)
    hF).2]
  ring

theorem tailHeatMoment_positive (μ : Measure ℝ) [IsProbabilityMeasure μ] {t : ℝ}
    (ht : 0 < t) (x : ℝ) : 0 < tailHeatMoment μ t (fun _ => 1) x :=
  mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
    (ambient_gaussian_normalizer_pos μ ht x)

end DiffusionLower.CurrentManuscript
