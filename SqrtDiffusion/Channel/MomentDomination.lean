import SqrtDiffusion.Channel.Averaging

/-! Bounds needed to integrate covariance energies. All prior-dependent conclusions
require only a probability measure. No MMSE derivative or averaged energy identity
is used. The Gaussian fourth moment dominates the squared covariance trace. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma integrable_posterior_rank_fluctuation (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) :
    Integrable (fun x => (innerSL ℝ (posteriorFluctuation μ u z x)).smulRight
      (posteriorFluctuation μ u z x)) (posterior μ u z) := by
  apply (memLp_posteriorFluctuation μ u z 2).integrable_norm_pow'.mono' (by unfold posteriorFluctuation; fun_prop)
  filter_upwards [] with x
  rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, pow_two]

lemma posteriorCovariance_eq_integral_rank (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) :
    posteriorCovariance μ u z =
      ∫ x, (innerSL ℝ (posteriorFluctuation μ u z x)).smulRight
        (posteriorFluctuation μ u z x) ∂posterior μ u z := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro w
  rw [posteriorCovariance, InnerProductSpace.continuousLinearMapOfBilin_apply,
    covarianceBilin_apply (memLp_signalPosterior_nat μ u z 2), signalPosterior,
    integral_map (by fun_prop) (by fun_prop),
    ContinuousLinearMap.integral_apply (integrable_posterior_rank_fluctuation μ u z)]
  have hU : MemLp (posteriorFluctuation μ u z) 2 (posterior μ u z) := memLp_posteriorFluctuation μ u z 2
  have hv := hU.const_inner (𝕜 := ℝ) v
  have hp : MemLp (fun x => inner ℝ v (posteriorFluctuation μ u z x) •
      posteriorFluctuation μ u z x) 1 (posterior μ u z) := hv.smul hU
  have hi : Integrable (fun x => inner ℝ v (posteriorFluctuation μ u z x) •
      posteriorFluctuation μ u z x) (posterior μ u z) := hp.integrable le_rfl
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [real_inner_comm w]
  simp_rw [real_inner_comm v]
  rw [← integral_inner hi]
  simp only [inner_smul_right]
  simp only [posteriorFluctuation, posteriorMean]
  rfl

lemma norm_posteriorCovariance_le_trace (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) :
    ‖posteriorCovariance μ u z‖ ≤ operatorTrace (posteriorCovariance μ u z) := by
  calc
    ‖posteriorCovariance μ u z‖ = ‖∫ x, (innerSL ℝ (posteriorFluctuation μ u z x)).smulRight
        (posteriorFluctuation μ u z x) ∂posterior μ u z‖ := by rw [posteriorCovariance_eq_integral_rank]
    _ ≤ ∫ x, ‖(innerSL ℝ (posteriorFluctuation μ u z x)).smulRight
        (posteriorFluctuation μ u z x)‖ ∂posterior μ u z := norm_integral_le_integral_norm _
    _ = operatorTrace (posteriorCovariance μ u z) := by
      simp only [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, ← pow_two,
        integral_posteriorFluctuation_norm_sq]

lemma measurable_posteriorCovariance (μ : Measure E) [IsProbabilityMeasure μ] :
    Measurable (fun p : ℝ × E => posteriorCovariance μ p.1 p.2) := by
  simp_rw [posteriorCovariance_eq_integral_rank]
  apply measurable_posterior_integral μ (f := fun p : (ℝ × E) × E =>
    (innerSL ℝ (posteriorFluctuation μ p.1.1 p.1.2 p.2)).smulRight
      (posteriorFluctuation μ p.1.1 p.1.2 p.2))
  have hc : Continuous (fun y : E => (innerSL ℝ y).smulRight y) := by fun_prop
  exact hc.measurable.comp (measurable_posteriorFluctuation μ)

lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {f : Ω → ℝ} (hf : MemLp f 2 ν) :
    (∫ x, f x ∂ν)^2 ≤ ∫ x, (f x)^2 ∂ν := by
  have h := variance_nonneg f ν
  rw [variance_eq_sub hf] at h
  exact sub_nonneg.mp h

lemma trace_posteriorCovariance_sq_le_noise_fourth (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) :
    operatorTrace (posteriorCovariance μ u z)^2 ≤
      ∫ x, ‖z - Real.exp u • x‖^4 ∂posterior μ u z := by
  have hr := (memLp_const z).sub ((memLp_posterior_nat μ u z 4).const_smul (Real.exp u))
  change MemLp (fun x : E => z - Real.exp u • x) 4 (posterior μ u z) at hr
  have hs : MemLp (fun x => ‖z - Real.exp u • x‖^2) 2 (posterior μ u z) := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    simpa only [← pow_mul] using hr.integrable_norm_pow'
  calc
    operatorTrace (posteriorCovariance μ u z)^2 ≤
        (∫ x, ‖z - Real.exp u • x‖^2 ∂posterior μ u z)^2 :=
      pow_le_pow_left₀ (trace_posteriorCovariance_nonneg μ u z)
        (trace_posteriorCovariance_le_noise_sq μ u z) 2
    _ ≤ ∫ x, (‖z - Real.exp u • x‖^2)^2 ∂posterior μ u z := sq_integral_le_integral_sq _ hs
    _ = _ := by simp only [← pow_mul]

lemma integrable_trace_posteriorCovariance_sq (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) : Integrable (fun z => operatorTrace (posteriorCovariance μ u z)^2) (outputLaw μ u) := by
  have hm : Measurable (fun z => operatorTrace (posteriorCovariance μ u z)^2) :=
    ((measurable_trace_posteriorCovariance μ).comp (measurable_const.prodMk measurable_id)).pow_const 2
  apply (integrable_posterior_noise_moment μ u 4).mono' hm.aestronglyMeasurable
  filter_upwards [] with z
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact trace_posteriorCovariance_sq_le_noise_fourth μ u z

lemma integrable_norm_posteriorCovariance_sq (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) : Integrable (fun z => ‖posteriorCovariance μ u z‖^2) (outputLaw μ u) := by
  have hm : Measurable (fun z => ‖posteriorCovariance μ u z‖^2) :=
    ((measurable_posteriorCovariance μ).comp (measurable_const.prodMk measurable_id)).norm.pow_const 2
  apply (integrable_trace_posteriorCovariance_sq μ u).mono' hm.aestronglyMeasurable
  filter_upwards [] with z
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_posteriorCovariance_le_trace μ u z) 2

noncomputable def covarianceEnergy (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) (z : E) : ℝ :=
  operatorTrace ((posteriorCovariance μ u z).comp (posteriorCovariance μ u z))

lemma measurable_covarianceEnergy (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) : Measurable (covarianceEnergy μ u) := by
  have hm := (measurable_posteriorCovariance μ).comp ((measurable_const (a := u)).prodMk (measurable_id (α := E)))
  change Measurable (fun z : E => posteriorCovariance μ u z) at hm
  have hc : Continuous (fun C : E →L[ℝ] E => operatorTrace (C.comp C)) := by fun_prop
  exact hc.measurable.comp hm

lemma norm_covarianceEnergy_le (μ : Measure E) [IsFiniteMeasure μ]
    (u : ℝ) (z : E) :
    ‖covarianceEnergy μ u z‖ ≤ ‖(operatorTrace : (E →L[ℝ] E) →L[ℝ] ℝ)‖ * ‖posteriorCovariance μ u z‖^2 := by
  unfold covarianceEnergy
  calc
    _ ≤ ‖(operatorTrace : (E →L[ℝ] E) →L[ℝ] ℝ)‖ *
      ‖(posteriorCovariance μ u z).comp (posteriorCovariance μ u z)‖ := (operatorTrace (ι := ι)).le_opNorm ((posteriorCovariance μ u z).comp (posteriorCovariance μ u z))
    _ ≤ _ := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg (operatorTrace (ι := ι)))

lemma integrable_covarianceEnergy (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) : Integrable (covarianceEnergy μ u) (outputLaw μ u) := by
  have hi := (integrable_norm_posteriorCovariance_sq μ u).const_mul ‖(operatorTrace : (E →L[ℝ] E) →L[ℝ] ℝ)‖
  exact hi.mono' (measurable_covarianceEnergy μ u).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_covarianceEnergy_le μ u))

lemma posteriorCovariance_symmetric (μ : Measure E) [IsFiniteMeasure μ]
    (u : ℝ) (z v w : E) :
    inner ℝ (posteriorCovariance μ u z v) w = inner ℝ v (posteriorCovariance μ u z w) := by
  rw [posteriorCovariance, InnerProductSpace.continuousLinearMapOfBilin_apply,
    ← real_inner_comm v, InnerProductSpace.continuousLinearMapOfBilin_apply]
  exact covarianceBilin_comm v w

lemma covarianceEnergy_eq_sum_norm_sq (μ : Measure E) [IsFiniteMeasure μ]
    (u : ℝ) (z : E) :
    covarianceEnergy μ u z = ∑ i, ‖posteriorCovariance μ u z (EuclideanSpace.basisFun ι ℝ i)‖^2 := by
  unfold covarianceEnergy operatorTrace
  change LinearMap.trace ℝ E ((posteriorCovariance μ u z).comp (posteriorCovariance μ u z)).toLinearMap = _
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun ι ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ _ (posteriorCovariance μ u z (posteriorCovariance μ u z _)) = _
  rw [← posteriorCovariance_symmetric, real_inner_self_eq_norm_sq]

lemma covarianceEnergy_nonneg (μ : Measure E) [IsFiniteMeasure μ]
    (u : ℝ) (z : E) : 0 ≤ covarianceEnergy μ u z := by
  rw [covarianceEnergy_eq_sum_norm_sq]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

end SqrtDiffusion.Channel
