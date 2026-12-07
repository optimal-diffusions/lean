import SqrtDiffusion.Channel.PolynomialDifferentiation
import SqrtDiffusion.Channel.JointDifferentiation
import SqrtDiffusion.Channel.CovarianceThirdMoment
/-! Joint scale/observation Gaussian polynomial differentiation. Uniform local
damping permits all polynomial observables without higher prior moments. -/

open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma exists_bound_polynomial_weight_uniform_scale (a₀ : ℝ) (ha₀ : 0 < a₀)
    (R : ℝ) (hR : 0 ≤ R) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (a : ℝ) (z x : E), a₀ ≤ a → ‖z‖ ≤ R →
      ‖x‖^n * quadraticWeight a z x ≤ B := by
  obtain ⟨B,hB,hb⟩ := exists_bound_norm_pow_quadraticWeight_uniform (ι := ι) a₀ ha₀ R hR n
  refine ⟨B,hB,fun a z x ha hz => ?_⟩
  have hratio : 1 ≤ a/a₀ := (le_div_iff₀ ha₀).mpr (by simpa using ha)
  have he : quadraticWeight a₀ z ((a/a₀) • x) = quadraticWeight a z x := by
    unfold quadraticWeight
    rw [smul_smul]
    congr 3
    field_simp
  have hn : ‖x‖ ≤ ‖(a/a₀) • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ a/a₀)]
    nlinarith [norm_nonneg x]
  calc
    _ ≤ ‖(a/a₀) • x‖^n * quadraticWeight a z x :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn n) (quadraticWeight_pos a z x).le
    _ ≤ B := by rw [← he]; exact hb z _ hz
lemma exists_bound_polynomial_joint_weight_derivative (a₀ a₁ : ℝ) (ha₀ : 0 < a₀)
    (R : ℝ) (hR : 0 ≤ R) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (a : ℝ) (z x : E), a₀ ≤ a → a ≤ a₁ → ‖z‖ ≤ R →
      quadraticWeight a z x * ‖z-a•x‖ * (1+‖x‖) * ‖x‖^n ≤ B := by
  obtain ⟨B₀,hB₀,hb₀⟩ := exists_bound_polynomial_weight_uniform_scale (ι := ι) a₀ ha₀ R hR n
  obtain ⟨B₁,hB₁,hb₁⟩ := exists_bound_polynomial_weight_uniform_scale (ι := ι) a₀ ha₀ R hR (n+1)
  obtain ⟨B₂,hB₂,hb₂⟩ := exists_bound_polynomial_weight_uniform_scale (ι := ι) a₀ ha₀ R hR (n+2)
  refine ⟨R*B₀+(R+|a₁|)*B₁+|a₁| *B₂, by positivity, fun a z x ha hA hz => ?_⟩
  have hw : 0 ≤ quadraticWeight a z x := (quadraticWeight_pos a z x).le
  have hapos : 0 < a := ha₀.trans_le ha
  have hn : ‖z-a•x‖ ≤ R+|a₁| *‖x‖ := by
    have h := norm_sub_le z (a•x)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hapos] at h
    have haa : a ≤ |a₁| := hA.trans (le_abs_self _)
    nlinarith [norm_nonneg x]
  calc
    _ ≤ quadraticWeight a z x * (R+|a₁| *‖x‖) * (1+‖x‖) * ‖x‖^n := by
      gcongr
    _ = R*(‖x‖^n*quadraticWeight a z x) + (R+|a₁|)*(‖x‖^(n+1)*quadraticWeight a z x) +
        |a₁| *(‖x‖^(n+2)*quadraticWeight a z x) := by
      simp only [pow_succ]; ring
    _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hb₀ a z x ha hz) hR)
      (mul_le_mul_of_nonneg_left (hb₁ a z x ha hz) (by positivity)))
      (mul_le_mul_of_nonneg_left (hb₂ a z x ha hz) (abs_nonneg _))
lemma hasFDerivAt_integral_weighted_polynomial_joint {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (μ : Measure E) [IsFiniteMeasure μ]
    (p : ℝ × E) (hp : 0 < p.1) {f : E → F} (hf : Continuous f)
    (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (hbound : ∀ x, ‖f x‖ ≤ K*‖x‖^n) :
    HasFDerivAt (fun q : ℝ × E => ∫ x, quadraticWeight q.1 q.2 x • f x ∂μ)
      (∫ x, (((-quadraticWeight p.1 p.2 x) • innerSL ℝ (p.2-p.1•x)).comp
        (channelResidualDerivative x)).smulRight (f x) ∂μ) p := by
  let r := min (p.1/2) 1
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  obtain ⟨B,hB,hb⟩ := exists_bound_polynomial_joint_weight_derivative (ι := ι)
    (p.1/2) (p.1+1) (by positivity) (‖p.2‖+1) (by positivity) n
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Metric.ball p r) (bound := fun _ => K*B) (Metric.ball_mem_nhds p hr)
  · exact Filter.Eventually.of_forall (fun q => by unfold quadraticWeight; fun_prop)
  · exact integrable_weighted_polynomial μ p.1 hp p.2 hf K hK n hbound
  · apply Continuous.aestronglyMeasurable
    apply (ContinuousLinearMap.smulRightL ℝ (ℝ × E) F).continuous₂.comp₂ _ hf
    apply Continuous.clm_comp
    · unfold quadraticWeight
      fun_prop
    · unfold channelResidualDerivative
      exact continuous_const.sub
        (ContinuousLinearMap.smulRightL ℝ (ℝ × E) E (ContinuousLinearMap.fst ℝ ℝ E)).continuous
  · filter_upwards [] with x q hq
    have hq' : ‖q-p‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hq
    have hd : |q.1-p.1| ≤ ‖q-p‖ := by simpa only [Real.norm_eq_abs, Prod.fst_sub] using norm_fst_le (q-p)
    have hd' := abs_le.mp (hd.trans hq'.le)
    have ha : p.1/2 ≤ q.1 := by have := min_le_left (p.1/2) (1:ℝ); dsimp [r] at hq'; linarith
    have hA : q.1 ≤ p.1+1 := by have := min_le_right (p.1/2) (1:ℝ); dsimp [r] at hq'; linarith
    have hz : ‖q.2‖ ≤ ‖p.2‖+1 := by
      have hh := norm_add_le (q.2-p.2) p.2
      have hh' : ‖q.2-p.2‖ ≤ ‖q-p‖ := by simpa only [Prod.snd_sub] using norm_snd_le (q-p)
      have := min_le_right (p.1/2) (1:ℝ)
      simp only [sub_add_cancel] at hh
      dsimp [r] at hq'
      linarith
    have hw : 0 ≤ quadraticWeight q.1 q.2 x := (quadraticWeight_pos q.1 q.2 x).le
    rw [ContinuousLinearMap.norm_smulRight_apply]
    have hc : ‖((-quadraticWeight q.1 q.2 x) • innerSL ℝ (q.2-q.1•x)).comp
        (channelResidualDerivative x)‖ ≤
        quadraticWeight q.1 q.2 x * ‖q.2-q.1•x‖ * (1+‖x‖) := by
      apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
      rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (quadraticWeight_pos _ _ _), innerSL_apply_norm]
      exact mul_le_mul_of_nonneg_left (norm_channelResidualDerivative_le x) (by positivity)
    calc
      _ ≤ (quadraticWeight q.1 q.2 x * ‖q.2-q.1•x‖ * (1+‖x‖)) * (K*‖x‖^n) :=
        mul_le_mul hc (hbound x) (norm_nonneg _) (by positivity)
      _ = K * (quadraticWeight q.1 q.2 x * ‖q.2-q.1•x‖ * (1+‖x‖) * ‖x‖^n) := by ring
      _ ≤ K*B := mul_le_mul_of_nonneg_left (hb q.1 q.2 x ha hA hz) hK
  · exact integrable_const _
  · filter_upwards [] with x q _
    exact (hasFDerivAt_quadraticWeight_joint q x).smul_const (f x)
lemma differentiableAt_posteriorPolynomialIntegral_joint {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) {f : E → F} (hf : Continuous f)
    (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (hbound : ∀ x, ‖f x‖ ≤ K*‖x‖^n) :
    DifferentiableAt ℝ (fun p : ℝ × E => ∫ x, f x ∂posterior μ p.1 p.2) (u,z) := by
  have he := (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt (x := (u,z))
  have ht := he.exp.prodMk ((ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt (x := (u,z)))
  have hN := ((hasFDerivAt_quadraticNormalizer_joint μ hμ (Real.exp u,z)).comp (u,z) ht).differentiableAt
  have hI := ((hasFDerivAt_integral_weighted_polynomial_joint μ (Real.exp u,z) (Real.exp_pos u)
    hf K hK n hbound).comp (u,z) ht).differentiableAt
  have h := (hN.inv (normalizer_pos μ u z).ne').smul hI
  convert h using 1
  funext p
  exact posterior_integral_eq_normalized μ p.1 p.2 f

lemma differentiableAt_posteriorMean_joint (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) :
    DifferentiableAt ℝ (fun p : ℝ × E => posteriorMean μ p.1 p.2) (u,z) := by
  have hI := differentiableAt_posteriorPolynomialIntegral_joint μ hμ u z
    (f := id) continuous_id 1 (by norm_num) 1 (by intro x; simp)
  have he := ((ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt (x := (u,z))).exp.differentiableAt
  have h := he.smul hI
  convert h using 1
  funext p
  rw [posteriorMean_eq_integral, integral_smul]
  rfl
lemma differentiableAt_posteriorCovariance_joint (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) :
    DifferentiableAt ℝ (fun p : ℝ × E => posteriorCovariance μ p.1 p.2) (u,z) := by
  have hf : Continuous (fun x : E => rankBilinear x x) := by
    exact (rankBilinear (ι := ι)).continuous₂.comp₂ continuous_id continuous_id
  have hb (x : E) : ‖rankBilinear x x‖ ≤ 1*‖x‖^2 := by
    simp only [rankBilinear_apply, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, one_mul, pow_two]
    exact le_rfl
  have hI := differentiableAt_posteriorPolynomialIntegral_joint μ hμ u z hf 1 (by norm_num) 2 hb
  have he := ((ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt (x := (u,z))).exp.differentiableAt
  have hm := differentiableAt_posteriorMean_joint μ hμ u z
  have hR := (hasFDerivAt_rank (posteriorMean μ u z)).differentiableAt.comp (u,z) hm
  have h := ((he.pow 2).smul hI).sub hR
  convert h using 1
  funext p
  rw [posteriorCovariance_eq_posterior_rank]
  congr 1
  simp only [map_smul, smul_apply, smul_smul, ← pow_two, integral_smul]
  rfl
end SqrtDiffusion.Channel
