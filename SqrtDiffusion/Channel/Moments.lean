import SqrtDiffusion.Channel.Posterior
import Mathlib.Probability.Moments.CovarianceBilin

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SqrtDiffusion.Channel
noncomputable section

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The normalized posterior density is bounded, so prior moments transfer. -/
lemma posterior_le_smul (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) (z : E) :
    posterior μ u z ≤ ENNReal.ofReal ((normalizer μ u z)⁻¹) • μ := by
  rw [posterior_eq_withDensity, ← withDensity_const]
  apply withDensity_mono
  filter_upwards [] with x
  apply ENNReal.ofReal_le_ofReal
  change quadraticWeight (Real.exp u) z x / normalizer μ u z ≤ _
  simpa only [one_div] using div_le_div_of_nonneg_right
    (quadraticWeight_le_one (Real.exp u) z x) (normalizer_pos μ u z).le

lemma memLp_posterior {F : Type*} [NormedAddCommGroup F] {f : E → F}
    {p : ℝ≥0∞} (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) (z : E)
    (hf : MemLp f p μ) : MemLp f p (posterior μ u z) :=
  (hf.smul_measure ENNReal.ofReal_ne_top).mono_measure (posterior_le_smul μ u z)

/-- Distribution of the scaled signal, used only for its posterior moments. -/
def signalPosterior (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) (z : E) : Measure E :=
  (posterior μ u z).map (fun x => Real.exp u • x)

lemma memLp_signalPosterior (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) (z : E)
    (hμ : MemLp id 2 μ) : MemLp id 2 (signalPosterior μ u z) := by
  rw [signalPosterior, memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
  exact (memLp_posterior μ u z hμ).const_smul (Real.exp u)

instance signalPosterior_isProbability (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) (z : E) :
    IsProbabilityMeasure (signalPosterior μ u z) := by
  unfold signalPosterior
  infer_instance

/-- Mean of the scaled signal, not the mean of the original data. -/
def posteriorMean (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) (z : E) : E :=
  ∫ y, y ∂signalPosterior μ u z

lemma posteriorMean_eq_integral (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) (z : E) :
    posteriorMean μ u z = ∫ x, Real.exp u • x ∂posterior μ u z := by
  rw [posteriorMean, signalPosterior, integral_map (by fun_prop) (by fun_prop)]

lemma posteriorMean_eq_smul_integral (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) (z : E) :
    posteriorMean μ u z = Real.exp u • ∫ x, x ∂posterior μ u z := by
  rw [posteriorMean_eq_integral, integral_smul]

/-- Centered covariance operator of the scaled signal. -/
def posteriorCovariance (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) (z : E) : E →L[ℝ] E :=
  InnerProductSpace.continuousLinearMapOfBilin (covarianceBilin (signalPosterior μ u z))

lemma posteriorCovariance_inner (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) (z : E)
    (hμ : MemLp id 2 μ) (v w : E) :
    inner ℝ (posteriorCovariance μ u z v) w =
      ∫ y, inner ℝ v (y - posteriorMean μ u z) *
        inner ℝ w (y - posteriorMean μ u z) ∂signalPosterior μ u z := by
  rw [posteriorCovariance, InnerProductSpace.continuousLinearMapOfBilin_apply,
    covarianceBilin_apply (memLp_signalPosterior μ u z hμ)]
  rfl

lemma posteriorCovariance_inner_eq_integral (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) (hμ : MemLp id 2 μ) (v w : E) :
    inner ℝ (posteriorCovariance μ u z v) w =
      ∫ x, inner ℝ v (Real.exp u • x - posteriorMean μ u z) *
        inner ℝ w (Real.exp u • x - posteriorMean μ u z) ∂posterior μ u z := by
  rw [posteriorCovariance_inner μ u z hμ, signalPosterior,
    integral_map (by fun_prop) (by fun_prop)]

lemma posteriorCovariance_nonneg (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) (z v : E) :
    0 ≤ inner ℝ (posteriorCovariance μ u z v) v := by
  rw [posteriorCovariance, InnerProductSpace.continuousLinearMapOfBilin_apply]
  exact covarianceBilin_self_nonneg v

end
end SqrtDiffusion.Channel
