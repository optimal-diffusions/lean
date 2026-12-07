import SqrtDiffusion.Channel.PosteriorPolynomialDerivative
import SqrtDiffusion.Channel.MomentDomination

/-! The derivative of the centered posterior covariance is its third centered
moment tensor. Gaussian damping supplies all conditional moments; only finite
prior second moments are needed for the source-facing derivative theorem. -/

open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
noncomputable def rankBilinear : E →L[ℝ] E →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.smulRightL ℝ E E).comp (innerSL ℝ)
lemma rankBilinear_apply (v w : E) : rankBilinear v w = (innerSL ℝ v).smulRight w := rfl
lemma hasFDerivAt_rank (m : E) :
    HasFDerivAt (fun y : E => rankBilinear y y) (rankBilinear m + rankBilinear.flip m) m := by
  have h := (rankBilinear (ι := ι)).hasFDerivAt.clm_apply (hasFDerivAt_id m)
  convert h using 1
  · rfl
  · simp only [ContinuousLinearMap.comp_id, id_eq]

lemma posteriorCovariance_eq_posterior_rank (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) :
    posteriorCovariance μ u z =
      (∫ x, rankBilinear (Real.exp u • x) (Real.exp u • x) ∂posterior μ u z) -
      rankBilinear (posteriorMean μ u z) (posteriorMean μ u z) := by
  rw [posterior_integral_eq_normalized, posteriorCovariance_eq_normalized_rank]
  rfl

lemma hasFDerivAt_posteriorCovariance_raw (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) :
    HasFDerivAt (posteriorCovariance μ u)
      ((∫ x, (innerSL ℝ (Real.exp u • x - posteriorMean μ u z)).smulRight
          (rankBilinear (Real.exp u • x) (Real.exp u • x)) ∂posterior μ u z) -
        (rankBilinear (posteriorMean μ u z) + rankBilinear.flip (posteriorMean μ u z)).comp
          (posteriorCovariance μ u z)) z := by
  have hf : Continuous (fun x : E => rankBilinear (Real.exp u • x) (Real.exp u • x)) := by fun_prop
  have hb (x : E) : ‖rankBilinear (Real.exp u • x) (Real.exp u • x)‖ ≤ (Real.exp u)^2 * ‖x‖^2 := by
    simp only [rankBilinear_apply, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm,
      norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    nlinarith
  have h := (hasFDerivAt_posteriorPolynomialIntegral_centered μ hμ u z hf ((Real.exp u)^2)
    (sq_nonneg _) 2 hb).sub ((hasFDerivAt_rank (posteriorMean μ u z)).comp z
      (hasFDerivAt_posteriorMean μ hμ u z))
  convert h using 1
  funext w
  exact posteriorCovariance_eq_posterior_rank μ u w

lemma integrable_fluctuation_inner_smul_rank (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z h : E) :
    Integrable (fun x => inner ℝ (posteriorFluctuation μ u z x) h •
      rankBilinear (posteriorFluctuation μ u z x) (posteriorFluctuation μ u z x)) (posterior μ u z) := by
  have hi := (memLp_posteriorFluctuation μ u z 3).integrable_norm_pow'.const_mul ‖h‖
  apply hi.mono' (by unfold posteriorFluctuation; fun_prop)
  filter_upwards [] with x
  rw [norm_smul, rankBilinear_apply, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
  calc
    _ ≤ (‖posteriorFluctuation μ u z x‖ * ‖h‖) *
        (‖posteriorFluctuation μ u z x‖ * ‖posteriorFluctuation μ u z x‖) :=
      mul_le_mul_of_nonneg_right (norm_inner_le_norm (𝕜 := ℝ) _ _) (by positivity)
    _ = _ := by ring

lemma posteriorCovariance_apply_eq_integral_fluctuation (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z h : E) :
    posteriorCovariance μ u z h =
      ∫ x, inner ℝ (posteriorFluctuation μ u z x) h • posteriorFluctuation μ u z x ∂posterior μ u z := by
  rw [posteriorCovariance_eq_integral_rank,
    ContinuousLinearMap.integral_apply (integrable_posterior_rank_fluctuation μ u z)]
  rfl

lemma integrable_fluctuation_inner_smul_fluctuation (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z h : E) :
    Integrable (fun x => inner ℝ (posteriorFluctuation μ u z x) h •
      posteriorFluctuation μ u z x) (posterior μ u z) := by
  have hU : MemLp (posteriorFluctuation μ u z) 2 (posterior μ u z) := memLp_posteriorFluctuation μ u z 2
  have hp : MemLp (fun x => inner ℝ (posteriorFluctuation μ u z x) h •
      posteriorFluctuation μ u z x) 1 (posterior μ u z) := (hU.inner_const (𝕜 := ℝ) h).smul hU
  exact hp.integrable le_rfl

lemma integral_fluctuation_inner (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z h : E) :
    (∫ x, inner ℝ (posteriorFluctuation μ u z x) h ∂posterior μ u z) = 0 := by
  simp_rw [real_inner_comm h]
  rw [integral_inner ((memLp_posteriorFluctuation μ u z 2).integrable (by norm_num)),
    integral_posteriorFluctuation, inner_zero_right]

lemma integral_raw_rank_centered_multiplier (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z h : E) :
    (∫ x, inner ℝ (posteriorFluctuation μ u z x) h •
      rankBilinear (Real.exp u • x) (Real.exp u • x) ∂posterior μ u z) =
    (∫ x, inner ℝ (posteriorFluctuation μ u z x) h •
      rankBilinear (posteriorFluctuation μ u z x) (posteriorFluctuation μ u z x) ∂posterior μ u z) +
    rankBilinear (posteriorMean μ u z) (posteriorCovariance μ u z h) +
    rankBilinear (posteriorCovariance μ u z h) (posteriorMean μ u z) := by
  let U := posteriorFluctuation μ u z
  let m := posteriorMean μ u z
  let c : E → ℝ := fun x => inner ℝ (U x) h
  have hcu := integrable_fluctuation_inner_smul_fluctuation μ u z h
  have hc : Integrable c (posterior μ u z) :=
    ((memLp_posteriorFluctuation μ u z 2).integrable (by norm_num)).inner_const h
  have h0 := integrable_fluctuation_inner_smul_rank μ u z h
  have h1 := (rankBilinear (ι := ι) m).integrable_comp hcu
  have h2 := ((rankBilinear (ι := ι)).flip m).integrable_comp hcu
  have h3 := hc.smul_const (rankBilinear m m)
  change Integrable (fun x => c x • U x) (posterior μ u z) at hcu
  change Integrable (fun x => c x • rankBilinear (U x) (U x)) (posterior μ u z) at h0
  change Integrable (fun x => rankBilinear m (c x • U x)) (posterior μ u z) at h1
  change Integrable (fun x => rankBilinear (c x • U x) m) (posterior μ u z) at h2
  have heq : (fun x => c x • rankBilinear (Real.exp u • x) (Real.exp u • x)) =
      (fun x => c x • rankBilinear (U x) (U x) + rankBilinear m (c x • U x) +
        rankBilinear (c x • U x) m + c x • rankBilinear m m) := by
    funext x
    have hy : Real.exp u • x = U x + m := by simp [U, m, posteriorFluctuation]
    rw [hy]
    simp only [map_add, add_apply, smul_add, map_smul, smul_apply]
    abel
  change (∫ x, c x • rankBilinear (Real.exp u • x) (Real.exp u • x) ∂posterior μ u z) = _
  rw [heq]
  have h01 : Integrable (fun x => c x • rankBilinear (U x) (U x) + rankBilinear m (c x • U x)) (posterior μ u z) := by
    apply (h0.norm.add h1.norm).mono' (h0.aestronglyMeasurable.add h1.aestronglyMeasurable)
    exact Filter.Eventually.of_forall (fun x => norm_add_le _ _)
  have h012 : Integrable (fun x => c x • rankBilinear (U x) (U x) + rankBilinear m (c x • U x) +
      rankBilinear (c x • U x) m) (posterior μ u z) := by
    apply (h01.norm.add h2.norm).mono' (h01.aestronglyMeasurable.add h2.aestronglyMeasurable)
    exact Filter.Eventually.of_forall (fun x => norm_add_le _ _)
  have hL2 := ((rankBilinear (ι := ι)).flip m).integral_comp_comm hcu
  simp only [ContinuousLinearMap.flip_apply] at hL2
  rw [integral_add h012 h3, integral_add h01 h2, integral_add h0 h1,
    (rankBilinear m).integral_comp_comm hcu, hL2, integral_smul_const]
  simp only [c, U, m, integral_fluctuation_inner, ← posteriorCovariance_apply_eq_integral_fluctuation]
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply, smul_apply, zero_smul, add_zero]

/-- The explicit canonical normed-space instance avoids an elaboration diamond
for nested continuous-linear-map spaces; it adds no mathematical hypothesis. -/
lemma integrable_posterior_third_rank (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) :
    @Integrable (E →L[ℝ] E →L[ℝ] E) _
      (@SeminormedAddGroup.toContinuousENorm (E →L[ℝ] E →L[ℝ] E)
        (inferInstance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E)).toSeminormedAddCommGroup.toSeminormedAddGroup) E inferInstance
      (fun x => (innerSL ℝ (posteriorFluctuation μ u z x)).smulRight
        (rankBilinear (posteriorFluctuation μ u z x) (posteriorFluctuation μ u z x))) (posterior μ u z) := by
  apply (memLp_posteriorFluctuation μ u z 3).integrable_norm_pow'.mono' (by unfold posteriorFluctuation; fun_prop)
  filter_upwards [] with x
  rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, rankBilinear_apply,
    ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
  exact le_of_eq (by ring)

lemma hasFDerivAt_posteriorCovariance_centered (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) :
    HasFDerivAt (posteriorCovariance μ u)
      (∫ x, (innerSL ℝ (posteriorFluctuation μ u z x)).smulRight
        (rankBilinear (posteriorFluctuation μ u z x) (posteriorFluctuation μ u z x)) ∂posterior μ u z) z := by
  have hf : Continuous (fun x : E => rankBilinear (Real.exp u • x) (Real.exp u • x)) := by fun_prop
  have hb (x : E) : ‖rankBilinear (Real.exp u • x) (Real.exp u • x)‖ ≤ (Real.exp u)^2 * ‖x‖^2 := by
    simp only [rankBilinear_apply, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm,
      norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    nlinarith
  have hi := integrable_posterior_polynomial_rank μ u z (posteriorMean μ u z) hf ((Real.exp u)^2) 2 hb
  convert hasFDerivAt_posteriorCovariance_raw μ hμ u z using 1
  apply ContinuousLinearMap.ext
  intro h
  rw [sub_apply, ContinuousLinearMap.integral_apply (integrable_posterior_third_rank μ u z),
    ContinuousLinearMap.integral_apply hi]
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, ContinuousLinearMap.comp_apply,
    add_apply, ContinuousLinearMap.flip_apply]
  change _ = (∫ x, inner ℝ (posteriorFluctuation μ u z x) h •
    rankBilinear (Real.exp u • x) (Real.exp u • x) ∂posterior μ u z) - _
  rw [integral_raw_rank_centered_multiplier]
  abel

lemma norm_fderiv_posteriorCovariance_le_third_moment (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) :
    ‖fderiv ℝ (posteriorCovariance μ u) z‖ ≤
      ∫ x, ‖posteriorFluctuation μ u z x‖^3 ∂posterior μ u z := by
  rw [(hasFDerivAt_posteriorCovariance_centered μ hμ u z).fderiv]
  calc
    _ ≤ ∫ x, ‖(innerSL ℝ (posteriorFluctuation μ u z x)).smulRight
        (rankBilinear (posteriorFluctuation μ u z x) (posteriorFluctuation μ u z x))‖ ∂posterior μ u z :=
      norm_integral_le_integral_norm _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, rankBilinear_apply,
        ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
      ring

end SqrtDiffusion.Channel
