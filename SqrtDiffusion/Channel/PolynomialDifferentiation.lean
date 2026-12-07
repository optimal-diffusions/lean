import SqrtDiffusion.Channel.CovarianceDerivative
import SqrtDiffusion.Channel.AllMoments
import SqrtDiffusion.Channel.Differentiation

/-! Local Gaussian damping bounds justify differentiation of polynomially
growing observables without prior higher moments. The resulting covariance
differentiability theorem retains only the source finite-second-moment hypothesis.
No derivative-energy integral identity is asserted here. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma exists_bound_norm_pow_quadraticWeight_uniform (a : ℝ) (ha : 0 < a)
    (R : ℝ) (hR : 0 ≤ R) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z x : E, ‖z‖ ≤ R → ‖x‖^n * quadraticWeight a z x ≤ C := by
  obtain ⟨D, hD, hDb⟩ := polynomial_gaussian_bound (show (0:ℝ) < 1/2 by norm_num) n
  let B := (R+1)/a
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B^n * D, mul_nonneg (pow_nonneg hB _) hD, fun z x hz => ?_⟩
  have hn : ‖x‖ ≤ B * (1+‖z-a•x‖) := by
    have h := norm_sub_le z (z-a•x)
    simp only [sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos ha] at h
    have hx : a * ‖x‖ ≤ (R+1) * (1+‖z-a•x‖) := by
      nlinarith [norm_nonneg (z-a•x)]
    dsimp [B]
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ ha).mpr (by simpa [mul_comm] using hx)
  calc
    ‖x‖^n * quadraticWeight a z x ≤ (B * (1+‖z-a•x‖))^n * quadraticWeight a z x :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn _) (quadraticWeight_pos a z x).le
    _ = B^n * ((1+‖z-a•x‖)^n * Real.exp (-(1/2)*‖z-a•x‖^2)) := by
      rw [mul_pow]
      unfold quadraticWeight
      rw [show -‖z-a•x‖^2/2 = -(1/2)*‖z-a•x‖^2 by ring]
      ring
    _ ≤ B^n * D := mul_le_mul_of_nonneg_left (hDb _ (norm_nonneg _)) (pow_nonneg hB _)

lemma exists_bound_polynomial_weight_derivative (a : ℝ) (ha : 0 < a)
    (R : ℝ) (hR : 0 ≤ R) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z x : E, ‖z‖ ≤ R →
      quadraticWeight a z x * ‖z-a•x‖ * ‖x‖^n ≤ C := by
  obtain ⟨B, hB, hb⟩ := exists_bound_norm_pow_quadraticWeight_uniform (ι := ι) a ha R hR n
  obtain ⟨D, hD, hd⟩ := exists_bound_norm_pow_quadraticWeight_uniform (ι := ι) a ha R hR (n+1)
  refine ⟨R*B+a*D, by positivity, fun z x hz => ?_⟩
  have hn : ‖z-a•x‖ ≤ R+a*‖x‖ := by
    have h := norm_sub_le z (a•x)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha] at h
    linarith
  calc
    _ ≤ quadraticWeight a z x * (R+a*‖x‖) * ‖x‖^n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (quadraticWeight_pos a z x).le) (pow_nonneg (norm_nonneg _) _)
    _ = R * (‖x‖^n * quadraticWeight a z x) + a * (‖x‖^(n+1) * quadraticWeight a z x) := by
      rw [pow_succ]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hb z x hz) hR)
      (mul_le_mul_of_nonneg_left (hd z x hz) ha.le)

lemma integrable_weighted_polynomial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E) [IsFiniteMeasure μ] (a : ℝ) (ha : 0 < a) (z : E)
    {f : E → F} (hf : Continuous f) (K : ℝ) (hK : 0 ≤ K) (n : ℕ)
    (hbound : ∀ x, ‖f x‖ ≤ K * ‖x‖^n) :
    Integrable (fun x => quadraticWeight a z x • f x) μ := by
  obtain ⟨B, hB, hb⟩ := exists_bound_norm_pow_quadraticWeight_uniform (ι := ι) a ha ‖z‖ (norm_nonneg _) n
  apply (integrable_const (K*B)).mono' (by unfold quadraticWeight; fun_prop)
  filter_upwards [] with x
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (quadraticWeight_pos a z x)]
  calc
    _ ≤ quadraticWeight a z x * (K * ‖x‖^n) :=
      mul_le_mul_of_nonneg_left (hbound x) (quadraticWeight_pos a z x).le
    _ = K * (‖x‖^n * quadraticWeight a z x) := by ring
    _ ≤ K*B := mul_le_mul_of_nonneg_left (hb z x le_rfl) hK

lemma hasFDerivAt_integral_weighted_polynomial {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure E) [IsFiniteMeasure μ] (a : ℝ) (ha : 0 < a) (z : E)
    {f : E → F} (hf : Continuous f) (K : ℝ) (hK : 0 ≤ K) (n : ℕ)
    (hbound : ∀ x, ‖f x‖ ≤ K * ‖x‖^n) :
    HasFDerivAt (fun w => ∫ x, quadraticWeight a w x • f x ∂μ)
      (∫ x, ((-quadraticWeight a z x) • innerSL ℝ (z-a•x)).smulRight (f x) ∂μ) z := by
  obtain ⟨B, hB, hb⟩ := exists_bound_polynomial_weight_derivative (ι := ι) a ha (‖z‖+1) (by positivity) n
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Metric.ball z 1) (bound := fun _ => K*B)
    (Metric.ball_mem_nhds z (by norm_num))
  · exact Filter.Eventually.of_forall fun w => by unfold quadraticWeight; fun_prop
  · exact integrable_weighted_polynomial μ a ha z hf K hK n hbound
  · unfold quadraticWeight
    fun_prop
  · filter_upwards [] with x w hw
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_neg,
      Real.norm_eq_abs, abs_of_pos (quadraticWeight_pos a w x), innerSL_apply_norm]
    have hn : ‖w‖ ≤ ‖z‖+1 := by
      have h := norm_sub_le w z
      have hh := norm_add_le (w-z) z
      have hw' : ‖w-z‖ < 1 := by simpa [dist_eq_norm] using hw
      simp only [sub_add_cancel] at hh
      linarith
    calc
      _ ≤ quadraticWeight a w x * ‖w-a•x‖ * (K*‖x‖^n) :=
        mul_le_mul_of_nonneg_left (hbound x) (mul_nonneg (quadraticWeight_pos a w x).le (norm_nonneg _))
      _ = K * (quadraticWeight a w x * ‖w-a•x‖ * ‖x‖^n) := by ring
      _ ≤ K*B := mul_le_mul_of_nonneg_left (hb w x hn) hK
  · exact integrable_const _
  · filter_upwards [] with x w _
    exact (hasFDerivAt_quadraticWeight a w x).smul_const _

lemma posteriorCovariance_eq_normalized_rank (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) :
    posteriorCovariance μ u z = (normalizer μ u z)⁻¹ •
      (∫ x, quadraticWeight (Real.exp u) z x •
        (innerSL ℝ (Real.exp u • x)).smulRight (Real.exp u • x) ∂μ) -
      (innerSL ℝ (posteriorMean μ u z)).smulRight (posteriorMean μ u z) := by
  rw [posteriorCovariance, centered_operator_eq_rank_integral _ (memLp_signalPosterior_nat μ u z 2) 0]
  simp only [sub_zero]
  change (∫ y, (innerSL ℝ y).smulRight y ∂(posterior μ u z).map (fun x => Real.exp u • x)) - _ = _
  rw [integral_map (by fun_prop) (by fun_prop), posterior_integral_eq_normalized]
  rfl

lemma differentiableAt_posteriorCovariance (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) : DifferentiableAt ℝ (posteriorCovariance μ u) z := by
  let f : E → E →L[ℝ] E := fun x => (innerSL ℝ (Real.exp u • x)).smulRight (Real.exp u • x)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hb (x : E) : ‖f x‖ ≤ (Real.exp u)^2 * ‖x‖^2 := by
    simp only [f, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm,
      norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    nlinarith
  have hR := hasFDerivAt_integral_weighted_polynomial μ (Real.exp u) (Real.exp_pos _) z
    hf ((Real.exp u)^2) (sq_nonneg _) 2 hb
  have hN := (hasFDerivAt_normalizer μ hμ u z).differentiableAt.inv (normalizer_pos μ u z).ne'
  have hm := (hasFDerivAt_posteriorMean μ hμ u z).differentiableAt
  have hrank : Differentiable ℝ (fun y : E => (innerSL ℝ y).smulRight y) := by
    have hc : ContDiff ℝ 1 (fun y : E => (innerSL ℝ y).smulRight y) :=
      (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).contDiff.smulRight contDiff_id
    exact hc.differentiable (by norm_num)
  have h := (hN.smul hR.differentiableAt).sub (hrank.differentiableAt.comp z hm)
  convert h using 1
  funext w
  exact posteriorCovariance_eq_normalized_rank μ u w

end SqrtDiffusion.Channel
