import SqrtDiffusion.Channel.PosteriorTime
import SqrtDiffusion.Channel.AllMoments
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma integral_centered_norm_sq (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) :
    (∫ y, ‖y - ∫ y, y ∂μ‖ ^ 2 ∂μ) =
      operatorTrace (InnerProductSpace.continuousLinearMapOfBilin (covarianceBilin μ)) := by
  have hi : Integrable (fun y : E => y) μ := hμ.integrable (by norm_num)
  rw [trace_centered_covariance μ hμ]
  simp_rw [norm_sub_sq_real]
  have hsq : Integrable (fun y : E => ‖y‖ ^ 2) μ := hμ.integrable_norm_pow'
  have hc : Integrable (fun y : E => 2 * inner ℝ y (∫ y, y ∂μ)) μ := (hi.inner_const _).const_mul 2
  have hd : Integrable (fun y : E => ‖y‖ ^ 2 - 2 * inner ℝ y (∫ y, y ∂μ)) μ := hsq.sub hc
  rw [integral_add hd (integrable_const _), integral_sub hsq hc, integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  rw [show (∫ y, inner ℝ y (∫ y, y ∂μ) ∂μ) = ‖∫ y, y ∂μ‖^2 by
    simp_rw [real_inner_comm (∫ y, y ∂μ)]
    rw [integral_inner hi, real_inner_self_eq_norm_sq]]
  ring

noncomputable def posteriorFluctuation (μ : Measure E) [IsFiniteMeasure μ]
    (u : ℝ) (z x : E) : E := Real.exp u • x - posteriorMean μ u z

noncomputable def posteriorTimeScore (μ : Measure E) [IsFiniteMeasure μ]
    (u : ℝ) (z x : E) : ℝ :=
  inner ℝ (z - posteriorMean μ u z) (posteriorFluctuation μ u z x) -
    (‖posteriorFluctuation μ u z x‖ ^ 2 - operatorTrace (posteriorCovariance μ u z))

lemma memLp_posteriorFluctuation (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) (n : ℕ) :
    MemLp (posteriorFluctuation μ u z) n (posterior μ u z) := by
  exact ((memLp_posterior_nat μ u z n).const_smul (Real.exp u)).sub (memLp_const _)

lemma integral_posteriorFluctuation (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) : ∫ x, posteriorFluctuation μ u z x ∂posterior μ u z = 0 := by
  have hY := (memLp_posterior_nat μ u z 2).const_smul (Real.exp u)
  change MemLp (fun x : E => Real.exp u • x) 2 (posterior μ u z) at hY
  simp only [posteriorFluctuation]
  rw [integral_sub (hY.integrable (by norm_num)) (integrable_const _),
    ← posteriorMean_eq_integral]
  simp

lemma integral_posteriorFluctuation_norm_sq (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) :
    (∫ x, ‖posteriorFluctuation μ u z x‖ ^ 2 ∂posterior μ u z) =
      operatorTrace (posteriorCovariance μ u z) := by
  rw [posteriorCovariance, ← integral_centered_norm_sq _ (memLp_signalPosterior_nat μ u z 2)]
  change _ = ∫ y, ‖y - posteriorMean μ u z‖^2 ∂(posterior μ u z).map (fun x => Real.exp u • x)
  rw [integral_map (by fun_prop) (by fun_prop)]
  rfl

lemma integral_posteriorTimeScore (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) : ∫ x, posteriorTimeScore μ u z x ∂posterior μ u z = 0 := by
  have hU := memLp_posteriorFluctuation μ u z 2
  have hi := hU.integrable (by norm_num)
  have hs : Integrable (fun x => ‖posteriorFluctuation μ u z x‖^2 -
      operatorTrace (posteriorCovariance μ u z)) (posterior μ u z) :=
    hU.integrable_norm_pow'.sub (integrable_const _)
  simp only [posteriorTimeScore]
  rw [integral_sub (hi.const_inner _) hs,
    integral_sub hU.integrable_norm_pow' (integrable_const _), integral_inner hi,
    integral_posteriorFluctuation, integral_posteriorFluctuation_norm_sq]
  simp

lemma memLp_posteriorTimeScore (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) : MemLp (posteriorTimeScore μ u z) 2 (posterior μ u z) := by
  have hU := memLp_posteriorFluctuation μ u z 4
  have hU2 := memLp_posteriorFluctuation μ u z 2
  have hs : MemLp (fun x => ‖posteriorFluctuation μ u z x‖ ^ 2) 2 (posterior μ u z) := by
    apply (memLp_two_iff_integrable_sq (by unfold posteriorFluctuation; fun_prop)).mpr
    simpa only [← pow_mul] using hU.integrable_norm_pow'
  exact (hU2.const_inner (𝕜 := ℝ) _).sub (hs.sub (memLp_const _))

noncomputable def posteriorFisherInformation (μ : Measure E) [IsFiniteMeasure μ]
    (u : ℝ) (z : E) : ℝ := ∫ x, posteriorTimeScore μ u z x ^ 2 ∂posterior μ u z

lemma integrable_posteriorTimeScore_sq (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) : Integrable (fun x => posteriorTimeScore μ u z x ^ 2) (posterior μ u z) :=
  (memLp_posteriorTimeScore μ u z).integrable_sq

lemma posteriorFisherInformation_nonneg (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) : 0 ≤ posteriorFisherInformation μ u z :=
  integral_nonneg (fun _ => sq_nonneg _)

lemma posteriorFisherInformation_eq_variance (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) :
    posteriorFisherInformation μ u z = variance (posteriorTimeScore μ u z) (posterior μ u z) := by
  rw [variance_eq_integral (memLp_posteriorTimeScore μ u z).aemeasurable,
    integral_posteriorTimeScore]
  simp only [sub_zero]
  rfl

lemma hasDerivAt_posteriorLogDensity_eq_timeScore (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {Z : ℝ → E} {u : ℝ}
    (hZ : HasDerivAt Z (posteriorMean μ u (Z u)) u) (x : E) :
    HasDerivAt (fun v => posteriorLogDensity μ v (Z v) x) (posteriorTimeScore μ u (Z u) x) u :=
  hasDerivAt_posteriorLogDensity_along_mean μ hμ hZ x

end SqrtDiffusion.Channel
