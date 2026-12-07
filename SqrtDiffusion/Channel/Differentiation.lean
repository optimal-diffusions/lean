import SqrtDiffusion.Channel.Moments
import Mathlib.Analysis.Calculus.ParametricIntegral
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma hasFDerivAt_quadraticWeight (a : ℝ) (z x : E) :
    HasFDerivAt (fun w => quadraticWeight a w x)
      ((-quadraticWeight a z x) • innerSL ℝ (z - a • x)) z := by
  have h := ((((hasFDerivAt_id z).sub_const (a • x)).norm_sq.neg).mul_const (1/2)).exp
  convert h using 1 <;> simp [quadraticWeight, div_eq_mul_inv, smul_smul]
  ext v
  simp
  ring

lemma norm_quadraticWeight_deriv_le (a : ℝ) (z x : E) :
    ‖(-quadraticWeight a z x) • innerSL ℝ (z - a • x)‖ ≤ ‖z‖ + |a| * ‖x‖ := by
  rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (quadraticWeight_pos a z x),
    innerSL_apply_norm]
  calc
    quadraticWeight a z x * ‖z - a • x‖ ≤ 1 * ‖z - a • x‖ :=
      mul_le_mul_of_nonneg_right (quadraticWeight_le_one a z x) (norm_nonneg _)
    _ ≤ ‖z‖ + |a| * ‖x‖ := by simpa [norm_smul, Real.norm_eq_abs] using norm_sub_le z (a • x)

lemma hasFDerivAt_quadraticNormalizer (μ : Measure E) [IsFiniteMeasure μ]
    (hμ : Integrable (fun x : E => ‖x‖) μ) (a : ℝ) (z : E) :
    HasFDerivAt (quadraticNormalizer μ a)
      (∫ x, (-quadraticWeight a z x) • innerSL ℝ (z - a • x) ∂μ) z := by
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Metric.ball z 1) (bound := fun x => ‖z‖ + 1 + |a| * ‖x‖)
    (Metric.ball_mem_nhds z (by norm_num))
  · exact Filter.Eventually.of_forall fun w => by unfold quadraticWeight; fun_prop
  · exact integrable_quadraticWeight μ a z
  · unfold quadraticWeight
    fun_prop
  · filter_upwards [] with x w hw
    apply (norm_quadraticWeight_deriv_le a w x).trans
    have hw' : ‖w - z‖ < 1 := by simpa [dist_eq_norm] using hw
    have hh := norm_add_le (w-z) z
    have : ‖w‖ ≤ ‖z‖ + 1 := by
      simp only [sub_add_cancel] at hh
      linarith
    linarith
  · exact (integrable_const (‖z‖ + 1)).add (hμ.const_mul |a|)
  · filter_upwards [] with x w _
    exact hasFDerivAt_quadraticWeight a w x

end SqrtDiffusion.Channel
