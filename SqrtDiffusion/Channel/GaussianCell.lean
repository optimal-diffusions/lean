import SqrtDiffusion.Channel.CenteredMomentBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Integral
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma integral_dist_sq_decomposition (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (z : E) :
    (∫ x, ‖z-x‖^2 ∂μ) = ‖z-∫ x, x ∂μ‖^2 + ∫ x, ‖x-∫ y, y ∂μ‖^2 ∂μ := by
  have hi : Integrable (fun x : E => x) μ := hμ.integrable (by norm_num)
  have hs : Integrable (fun x : E => ‖x‖^2) μ := hμ.integrable_norm_pow'
  have formula (c : E) : (∫ x, ‖c-x‖^2 ∂μ) = ‖c‖^2 - 2*inner ℝ c (∫ x, x ∂μ) + ∫ x, ‖x‖^2 ∂μ := by
    simp_rw [norm_sub_sq_real]
    have hc : Integrable (fun x : E => 2 * inner ℝ c x) μ := (hi.const_inner c).const_mul 2
    have hd : Integrable (fun x : E => ‖c‖^2 - 2 * inner ℝ c x) μ := (integrable_const _).sub hc
    rw [integral_add hd hs,
      integral_sub (integrable_const _) hc, integral_const_mul,
      integral_inner hi]
    simp
  rw [formula]
  have hm := formula (∫ x, x ∂μ)
  simp_rw [norm_sub_rev] at hm
  rw [hm, norm_sub_sq_real, real_inner_self_eq_norm_sq]
  ring
lemma gaussian_convolution_jensen (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (z : E) :
    Real.exp (-(‖z-∫ x, x ∂μ‖^2 + ∫ x, ‖x-∫ y, y ∂μ‖^2 ∂μ)/2) ≤
      ∫ x, Real.exp (-‖z-x‖^2/2) ∂μ := by
  have hs : Integrable (fun x => ‖z-x‖^2) μ := ((memLp_const z).sub hμ).integrable_norm_pow'
  have he : Integrable (fun x => Real.exp (-‖z-x‖^2/2)) μ := by
    apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖z-x‖])
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    isClosed_univ (by simp) ((hs.neg).div_const 2) he
  simp only [Pi.neg_apply] at hj
  rw [integral_div, integral_neg, integral_dist_sq_decomposition μ hμ z] at hj
  exact hj
lemma memLp_of_ae_ball (μ : Measure E) [IsProbabilityMeasure μ]
    (c : E) (r : ℝ) (h : ∀ᵐ x ∂μ, ‖x-c‖ ≤ r) (p : ℝ≥0∞) : MemLp id p μ := by
  apply MemLp.of_bound aestronglyMeasurable_id (r+‖c‖)
  filter_upwards [h] with x hx
  calc
    ‖x‖ = ‖(x-c)+c‖ := by congr 1; abel
    _ ≤ ‖x-c‖+‖c‖ := norm_add_le _ _
    _ ≤ r+‖c‖ := add_le_add hx le_rfl
lemma norm_mean_sub_center_le (μ : Measure E) [IsProbabilityMeasure μ]
    (c : E) (r : ℝ) (h : ∀ᵐ x ∂μ, ‖x-c‖ ≤ r) : ‖(∫ x, x ∂μ)-c‖ ≤ r := by
  have hi : Integrable (fun x : E => x) μ := (memLp_of_ae_ball μ c r h 2).integrable (by norm_num)
  have hb := norm_integral_le_of_norm_le_const h
  rw [integral_sub hi (integrable_const _)] at hb
  simpa using hb
lemma ae_norm_sub_mean_le_of_ball (μ : Measure E) [IsProbabilityMeasure μ]
    (c : E) (r : ℝ) (h : ∀ᵐ x ∂μ, ‖x-c‖ ≤ r) : ∀ᵐ x ∂μ, ‖x-∫ y, y ∂μ‖ ≤ 2*r := by
  have hm := norm_mean_sub_center_le μ c r h
  filter_upwards [h] with x hx
  calc
    ‖x-∫ y, y ∂μ‖ = ‖(x-c)+(c-∫ y, y ∂μ)‖ := by congr 1; abel
    _ ≤ ‖x-c‖+‖c-∫ y, y ∂μ‖ := norm_add_le _ _
    _ ≤ 2*r := by rw [norm_sub_rev c]; linarith
lemma integral_centered_sq_le_ball (μ : Measure E) [IsProbabilityMeasure μ]
    (c : E) {r : ℝ} (hr : 0 ≤ r) (h : ∀ᵐ x ∂μ, ‖x-c‖ ≤ r) :
    (∫ x, ‖x-∫ y, y ∂μ‖^2 ∂μ) ≤ r^2 := by
  have hl := memLp_of_ae_ball μ c r h 2
  have hs : Integrable (fun x => ‖c-x‖^2) μ := ((memLp_const c).sub hl).integrable_norm_pow'
  have hb : (∫ x, ‖c-x‖^2 ∂μ) ≤ r^2 := by
    calc
      _ ≤ ∫ _, r^2 ∂μ := integral_mono_ae hs (integrable_const _) (by
        filter_upwards [h] with x hx
        rw [norm_sub_rev c]
        exact (sq_le_sq₀ (norm_nonneg _) hr).mpr hx)
      _ = r^2 := by simp
  rw [integral_dist_sq_decomposition μ hl c] at hb
  nlinarith [sq_nonneg ‖c-∫ x, x ∂μ‖]
end SqrtDiffusion.Channel
