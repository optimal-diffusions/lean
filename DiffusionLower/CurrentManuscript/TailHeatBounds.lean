import DiffusionLower.CurrentManuscript.TailHeat
import DiffusionLower.Revision20261203.LogUniformKernel

/-! The normalized tail first moment costs exactly one logarithmic scale. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

namespace DiffusionLower.CurrentManuscript
open Revision20261203

theorem tailHeatMoment_mean_cross {a R ell t x : ℝ}
    (ha : 0 < a) (haR : a < R) (hell : 0 < ell) (hella : ell ≤ a) :
    tailHeatMoment (tailCoreLaw a R ell) t id x*tailHeatMoment (tailReciprocalLaw a R) t (fun _ => 1) x ≤
      tailHeatMoment (tailReciprocalLaw a R) t id x*tailHeatMoment (tailCoreLaw a R ell) t (fun _ => 1) x := by
  rw [tailHeatMoment_core haR hell continuous_id,tailHeatMoment_tail ha haR continuous_const,
    tailHeatMoment_tail ha haR continuous_id,tailHeatMoment_core haR hell continuous_const]
  simp only [id_eq,mul_one]
  have hh := mul_le_mul_of_nonneg_left (tail_core_posterior_mean_cross (t := t) (x := x) ha haR hell hella)
    (sq_nonneg (Real.sqrt (2*Real.pi*t))⁻¹)
  convert hh using 1 <;> ring

theorem tailHeatMoment_tail_first_le {a R t : ℝ} (ha : 0 < a) (haR : a < R)
    (ht : 0 < t) (x : ℝ) :
    tailHeatMoment (tailReciprocalLaw a R) t id x ≤ (Real.log (R/a))⁻¹ := by
  let k := gaussianPDFReal 0 (Real.toNNReal t)
  have hk : Integrable k := integrable_gaussianPDFReal _ _
  have hk0 : ∀ z, 0 ≤ k z := gaussianPDFReal_nonneg _ _
  have hMass : (∫ z, k z)=1 := integral_gaussianPDFReal_eq_one _ (ne_of_gt (Real.toNNReal_pos.mpr ht))
  have hh := logUniform_shift_integral_le_one haR.le hk hk0 hMass x
  have he : tailHeatMoment (tailReciprocalLaw a R) t id x =
      (Real.log (R/a))⁻¹*(∫ u in a..R, k (x-u)) := by
    rw [tailHeatMoment_tail ha haR continuous_id,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le haR.le] at hy
    have hy0 := (ha.trans_le hy.1).ne'
    dsimp [k,gaussianPDFReal,tailGaussianLikelihood]
    rw [max_eq_left ht.le,sub_zero]
    field_simp
  rw [he]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hh
    (inv_nonneg.mpr (Real.log_pos ((one_lt_div ha).mpr haR)).le)

theorem tailHeatMoment_core_first_nonneg {a R ell t : ℝ} (ha : 0 < a) (_haR : a < R)
    (_hell : 0 < ell) (ht : 0 < t) (x : ℝ) :
    0 ≤ tailHeatMoment (tailCoreLaw a R ell) t id x := by
  unfold tailHeatMoment ambientGaussianMoment
  apply mul_nonneg (by positivity)
  apply integral_nonneg_of_ae
  filter_upwards [tailCoreLaw_ae_mem a R ell] with y hy
  exact mul_nonneg (ha.trans_le hy.1).le (ambient_gaussian_weight_bound ht x y).1.le

end DiffusionLower.CurrentManuscript
