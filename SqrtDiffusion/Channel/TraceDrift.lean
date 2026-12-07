import SqrtDiffusion.Channel.CenteredTimeDerivative
import SqrtDiffusion.Channel.OperatorMomentBounds
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma integral_fluctuation_covariance_quadratic (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) :
    (∫ x, inner ℝ (posteriorFluctuation μ u z x)
      (posteriorCovariance μ u z (posteriorFluctuation μ u z x)) ∂posterior μ u z) = covarianceEnergy μ u z := by
  let C := posteriorCovariance μ u z
  let L : (E →L[ℝ] E) →L[ℝ] ℝ := operatorTrace.comp (ContinuousLinearMap.compL ℝ E E E C)
  have h := L.integral_comp_comm (integrable_posterior_rank_fluctuation μ u z)
  rw [← posteriorCovariance_eq_integral_rank] at h
  have he (y : E) : C.comp ((innerSL ℝ y).smulRight y) = (innerSL ℝ y).smulRight (C y) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, map_smul]
  change (∫ x, operatorTrace (C.comp ((innerSL ℝ (posteriorFluctuation μ u z x)).smulRight
    (posteriorFluctuation μ u z x))) ∂posterior μ u z) = operatorTrace (C.comp C) at h
  simpa only [he, operatorTrace_smulRight, innerSL_apply_apply, C, covarianceEnergy] using h
lemma integrable_fluctuation_covariance_quadratic (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) :
    Integrable (fun x => inner ℝ (posteriorFluctuation μ u z x)
      (posteriorCovariance μ u z (posteriorFluctuation μ u z x))) (posterior μ u z) := by
  apply ((memLp_posteriorFluctuation μ u z 2).integrable_norm_pow'.const_mul
    ‖posteriorCovariance μ u z‖).mono' (by unfold posteriorFluctuation; fun_prop)
  filter_upwards [] with x
  rw [Real.norm_eq_abs]
  calc
    _ ≤ ‖posteriorFluctuation μ u z x‖ * ‖posteriorCovariance μ u z (posteriorFluctuation μ u z x)‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ ‖posteriorCovariance μ u z‖ * ‖posteriorFluctuation μ u z x‖^2 := by
      nlinarith [(posteriorCovariance μ u z).le_opNorm (posteriorFluctuation μ u z x),
        norm_nonneg (posteriorFluctuation μ u z x)]

noncomputable def posteriorTraceDrift (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) (z x : E) : ℝ :=
  2 * inner ℝ (posteriorFluctuation μ u z x)
    (posteriorFluctuation μ u z x - posteriorCovariance μ u z
      (z-posteriorMean μ u z+posteriorFluctuation μ u z x) + posteriorThirdVector μ u z)

lemma posteriorTraceDrift_expand (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) (z x : E) :
    posteriorTraceDrift μ u z x = 2 * (‖posteriorFluctuation μ u z x‖^2 -
      inner ℝ (posteriorFluctuation μ u z x) (posteriorCovariance μ u z (z-posteriorMean μ u z)) -
      inner ℝ (posteriorFluctuation μ u z x) (posteriorCovariance μ u z (posteriorFluctuation μ u z x)) +
      inner ℝ (posteriorFluctuation μ u z x) (posteriorThirdVector μ u z)) := by
  simp only [posteriorTraceDrift, map_add, inner_add_right, inner_sub_right, real_inner_self_eq_norm_sq]
  ring

lemma integrable_posteriorTraceDrift (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) (z : E) :
    Integrable (posteriorTraceDrift μ u z) (posterior μ u z) := by
  have hU : MemLp (posteriorFluctuation μ u z) 2 (posterior μ u z) := memLp_posteriorFluctuation μ u z 2
  have hi := hU.integrable (by norm_num)
  have h := (((hU.integrable_norm_pow').sub (hi.inner_const (𝕜 := ℝ) (posteriorCovariance μ u z (z-posteriorMean μ u z)))).sub
    (integrable_fluctuation_covariance_quadratic μ u z)).add (hi.inner_const (𝕜 := ℝ) (posteriorThirdVector μ u z)) |>.const_mul 2
  convert h using 1
  funext x
  exact posteriorTraceDrift_expand μ u z x

lemma integral_posteriorTraceDrift (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) (z : E) :
    (∫ x, posteriorTraceDrift μ u z x ∂posterior μ u z) =
      2 * operatorTrace (posteriorCovariance μ u z) - 2 * covarianceEnergy μ u z := by
  have hU : MemLp (posteriorFluctuation μ u z) 2 (posterior μ u z) := memLp_posteriorFluctuation μ u z 2
  have hi := hU.integrable (by norm_num)
  have hlin := hi.inner_const (𝕜 := ℝ) (posteriorCovariance μ u z (z-posteriorMean μ u z))
  have hquad := integrable_fluctuation_covariance_quadratic μ u z
  have hthird := hi.inner_const (𝕜 := ℝ) (posteriorThirdVector μ u z)
  have hs1 : Integrable (fun x => ‖posteriorFluctuation μ u z x‖^2 -
      inner ℝ (posteriorFluctuation μ u z x) (posteriorCovariance μ u z (z-posteriorMean μ u z))) (posterior μ u z) :=
    hU.integrable_norm_pow'.sub hlin
  have hs2 : Integrable (fun x => ‖posteriorFluctuation μ u z x‖^2 -
      inner ℝ (posteriorFluctuation μ u z x) (posteriorCovariance μ u z (z-posteriorMean μ u z)) -
      inner ℝ (posteriorFluctuation μ u z x) (posteriorCovariance μ u z (posteriorFluctuation μ u z x))) (posterior μ u z) :=
    hs1.sub hquad
  simp_rw [posteriorTraceDrift_expand]
  rw [integral_const_mul, integral_add hs2 hthird,
    integral_sub hs1 hquad,
    integral_sub hU.integrable_norm_pow' hlin,
    integral_posteriorFluctuation_norm_sq, integral_fluctuation_covariance_quadratic]
  simp_rw [real_inner_comm (posteriorCovariance μ u z (z-posteriorMean μ u z)), real_inner_comm (posteriorThirdVector μ u z)]
  rw [integral_inner hi, integral_inner hi, integral_posteriorFluctuation]
  simp only [inner_zero_right, sub_zero, add_zero]
  ring
lemma hasDerivAt_noise_norm_sq_traceDrift (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (x g : E) :
    HasDerivAt (fun t => ‖posteriorNoiseField μ t x g‖^2)
      (posteriorTraceDrift μ u (Real.exp u•x+g) x) u := by
  have h := hasDerivAt_posteriorNoiseField_norm_sq_time μ u x g
  have he : Real.exp u•x+g-posteriorMean μ u (Real.exp u•x+g) +
      posteriorFluctuation μ u (Real.exp u•x+g) x =
      g+(2:ℝ)•posteriorNoiseField μ u x g := by
    unfold posteriorFluctuation posteriorNoiseField
    module
  unfold posteriorTraceDrift
  rw [he]
  exact h

lemma traceDrift_abs_bound (U r T : E) (C : E →L[ℝ] E) :
    |2 * inner ℝ U (U-C (r+U)+T)| ≤
      3*‖U‖^2+2*‖U‖^4+‖C‖^4+‖C‖^2+‖r‖^2+‖T‖^2 := by
  have hC : ‖C (r+U)‖ ≤ ‖C‖*(‖r‖+‖U‖) :=
    (C.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))
  have hN : ‖U-C (r+U)+T‖ ≤ ‖U‖+‖C‖*(‖r‖+‖U‖)+‖T‖ := by
    have h1 := norm_add_le (U-C (r+U)) T
    have h2 := norm_sub_le U (C (r+U))
    linarith
  calc
    _ ≤ 2 * (‖U‖ * (‖U‖+‖C‖*(‖r‖+‖U‖)+‖T‖)) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_mul_of_nonneg_left
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hN (norm_nonneg _))) (by norm_num)
    _ ≤ _ := by
      nlinarith [sq_nonneg (‖C‖*‖U‖-‖r‖), sq_nonneg (‖C‖^2-‖U‖^2),
        sq_nonneg (‖C‖-‖U‖^2), sq_nonneg (‖T‖-‖U‖), sq_nonneg (‖C‖^2), sq_nonneg (‖U‖^2)]
end SqrtDiffusion.Channel
