import SqrtDiffusion.Channel.CovarianceDerivative
import Mathlib.Analysis.InnerProductSpace.Trace
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
noncomputable def operatorTrace : (E →L[ℝ] E) →L[ℝ] ℝ :=
  ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
lemma operatorTrace_smulRight (f : E →L[ℝ] ℝ) (x : E) :
    operatorTrace (f.smulRight x) = f x := by
  change LinearMap.trace ℝ E (f.toLinearMap.smulRight x) = _
  exact LinearMap.trace_smulRight _ _

lemma hasDerivAt_quadraticWeight_scale (a : ℝ) (z x : E) :
    HasDerivAt (fun b => quadraticWeight b z x)
      (quadraticWeight a z x * inner ℝ (z - a • x) x) a := by
  have h := ((((hasDerivAt_const a z).sub ((hasDerivAt_id a).smul_const x)).norm_sq.neg).mul_const (1/2)).exp
  convert h using 1
  · ext b
    simp [quadraticWeight, div_eq_mul_inv]
  · simp [quadraticWeight, real_inner_comm, div_eq_mul_inv]
    ring

lemma norm_quadraticWeight_scale_deriv_le (a : ℝ) (z x : E) :
    ‖quadraticWeight a z x * inner ℝ (z - a • x) x‖ ≤
      ‖z‖ * ‖x‖ + |a| * ‖x‖ ^ 2 := by
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (quadraticWeight_pos a z x)]
  calc
    quadraticWeight a z x * ‖inner ℝ (z - a • x) x‖ ≤ 1 * ‖inner ℝ (z - a • x) x‖ :=
      mul_le_mul_of_nonneg_right (quadraticWeight_le_one a z x) (norm_nonneg _)
    _ ≤ ‖z-a•x‖ * ‖x‖ := by simpa using norm_inner_le_norm (𝕜 := ℝ) (z-a•x) x
    _ ≤ (‖z‖ + |a| * ‖x‖) * ‖x‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa [norm_smul, Real.norm_eq_abs] using norm_sub_le z (a•x)
    _ = _ := by ring

lemma hasDerivAt_quadraticNormalizer_scale (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (a : ℝ) (z : E) :
    HasDerivAt (fun b => quadraticNormalizer μ b z)
      (∫ x, quadraticWeight a z x * inner ℝ (z - a • x) x ∂μ) a := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun b x => quadraticWeight b z x)
    (F' := fun b x => quadraticWeight b z x * inner ℝ (z-b•x) x)
    (s := Metric.ball a 1)
    (bound := fun x : E => ‖z‖ * ‖x‖ + (|a|+1) * ‖x‖ ^ 2)
    (Metric.ball_mem_nhds a (by norm_num)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Filter.Eventually.of_forall fun b => by unfold quadraticWeight; fun_prop
  · exact integrable_quadraticWeight μ a z
  · unfold quadraticWeight
    fun_prop
  · filter_upwards [] with x b hb
    apply (norm_quadraticWeight_scale_deriv_le b z x).trans
    have hb' : |b-a| < 1 := by simpa [Real.dist_eq] using hb
    have hh := abs_add_le (b-a) a
    simp only [sub_add_cancel] at hh
    have hn : |b| ≤ |a| + 1 := by linarith
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hn (sq_nonneg _))
  · exact ((hμ.integrable (by norm_num)).norm.const_mul ‖z‖).add
      (hμ.norm.integrable_sq.const_mul (|a|+1))
  · filter_upwards [] with x b _
    exact hasDerivAt_quadraticWeight_scale b z x

lemma hasDerivAt_normalizer_time (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) :
    HasDerivAt (fun v => normalizer μ v z)
      (∫ x, quadraticWeight (Real.exp u) z x *
        inner ℝ (z - Real.exp u • x) (Real.exp u • x) ∂μ) u := by
  have h := (hasDerivAt_quadraticNormalizer_scale μ hμ (Real.exp u) z).comp u (Real.hasDerivAt_exp u)
  convert h using 1
  · rfl
  · rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [inner_smul_right]
    ring

lemma hasDerivAt_outputDensity_time (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) :
    HasDerivAt (fun v => outputDensity μ v z)
      (gaussianConstant ι * ∫ x, quadraticWeight (Real.exp u) z x *
        inner ℝ (z - Real.exp u • x) (Real.exp u • x) ∂μ) u :=
  (hasDerivAt_normalizer_time μ hμ u z).const_mul _

lemma integrable_weighted_signal_deriv (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (a : ℝ) (z : E) :
    Integrable (fun x => ((-quadraticWeight a z x) • innerSL ℝ (z-a•x)).smulRight (a•x)) μ := by
  have hi : Integrable (fun x : E => (‖z‖ * |a|) * ‖x‖ + |a| ^ 2 * ‖x‖ ^ 2) μ :=
    ((hμ.integrable (by norm_num)).norm.const_mul (‖z‖ * |a|)).add
      (hμ.norm.integrable_sq.const_mul (|a| ^ 2))
  apply hi.mono' (by unfold quadraticWeight; fun_prop)
  filter_upwards [] with x
  rw [ContinuousLinearMap.norm_smulRight_apply]
  apply (mul_le_mul_of_nonneg_right (norm_quadraticWeight_deriv_le a z x) (norm_nonneg _)).trans
  rw [norm_smul, Real.norm_eq_abs]
  exact le_of_eq (by ring)

/-- Divergence as the real trace of the spatial Fréchet derivative. -/
noncomputable def spatialDivergence (F : E → E) (z : E) : ℝ :=
  operatorTrace (fderiv ℝ F z)

noncomputable def outputFlux (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) (z : E) : E :=
  outputDensity μ u z • posteriorMean μ u z

lemma outputFlux_eq_integral (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) (z : E) :
    outputFlux μ u z = gaussianConstant ι •
      ∫ x, quadraticWeight (Real.exp u) z x • (Real.exp u • x) ∂μ := by
  rw [weighted_integral_eq_normalizer_smul, ← posteriorMean_eq_integral,
    smul_smul]
  rfl

lemma hasFDerivAt_outputFlux (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) :
    HasFDerivAt (outputFlux μ u)
      (gaussianConstant ι • ∫ x,
        ((-quadraticWeight (Real.exp u) z x) • innerSL ℝ (z-Real.exp u•x)).smulRight
          (Real.exp u•x) ∂μ) z := by
  convert (hasFDerivAt_weighted_signal_integral μ hμ (Real.exp u) z).const_smul (gaussianConstant ι) using 1
  funext w
  exact outputFlux_eq_integral μ u w

lemma spatialDivergence_outputFlux (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) :
    spatialDivergence (outputFlux μ u) z =
      -(gaussianConstant ι * ∫ x, quadraticWeight (Real.exp u) z x *
        inner ℝ (z - Real.exp u • x) (Real.exp u • x) ∂μ) := by
  rw [spatialDivergence, (hasFDerivAt_outputFlux μ hμ u z).fderiv, map_smul,
    ← operatorTrace.integral_comp_comm (integrable_weighted_signal_deriv μ hμ (Real.exp u) z)]
  simp only [operatorTrace_smulRight, smul_apply, innerSL_apply_apply, smul_eq_mul, neg_mul,
    integral_neg, mul_neg]

lemma hasDerivAt_outputDensity_continuity (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) :
    HasDerivAt (fun v => outputDensity μ v z) (-spatialDivergence (outputFlux μ u) z) u := by
  rw [spatialDivergence_outputFlux μ hμ u z, neg_neg]
  exact hasDerivAt_outputDensity_time μ hμ u z

lemma outputDensity_continuity (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) :
    deriv (fun v => outputDensity μ v z) u = -spatialDivergence (outputFlux μ u) z :=
  (hasDerivAt_outputDensity_continuity μ hμ u z).deriv

end SqrtDiffusion.Channel
