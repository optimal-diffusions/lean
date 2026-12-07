import SqrtDiffusion.Channel.PosteriorCopyDensity
import SqrtDiffusion.Channel.GaussianPairExponential
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma jointLaw_noise_marginal (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    (jointLaw μ u).map (fun p => p.1-Real.exp u • p.2) = stdGaussian E := by
  rw [jointLaw_eq_map, Measure.map_map (by fun_prop) (by fun_prop)]
  have he : (fun p : E × E => (Real.exp u • p.1+p.2)-Real.exp u • p.1) = Prod.snd := by
    funext p; simp
  change (μ.prod (stdGaussian E)).map (fun p => (Real.exp u • p.1+p.2)-Real.exp u • p.1) = _
  rw [he, Measure.map_snd_prod, measure_univ, one_smul]
lemma posteriorCopyLaw_first_noise_marginal (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    (posteriorCopyLaw μ u).map (fun p => p.1-Real.exp u • p.2.1) = stdGaussian E := by
  rw [← jointLaw_noise_marginal μ u, ← posteriorCopyLaw_first_marginal μ u,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl
lemma posteriorCopyLaw_second_noise_marginal (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    (posteriorCopyLaw μ u).map (fun p => p.1-Real.exp u • p.2.2) = stdGaussian E := by
  rw [← jointLaw_noise_marginal μ u, ← posteriorCopyLaw_second_marginal μ u,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl
lemma posteriorCopy_ambient_exponential (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    Integrable (fun p : E × (E × E) => Real.exp ((1/32:ℝ)*
      (‖Real.exp u • p.2.2-Real.exp u • p.2.1‖^2+|posteriorCopyNoiseInner μ u p.1 p.2.1 p.2.2|)))
      (posteriorCopyLaw μ u) ∧
    (∫ p : E × (E × E), Real.exp ((1/32:ℝ)*
      (‖Real.exp u • p.2.2-Real.exp u • p.2.1‖^2+|posteriorCopyNoiseInner μ u p.1 p.2.1 p.2.2|))
      ∂posteriorCopyLaw μ u) ≤ Real.exp ((Fintype.card ι : ℝ)/2) := by
  have h := gaussian_pair_exp_integrable_and_bound (posteriorCopyLaw μ u)
    (fun p => p.1-Real.exp u • p.2.1) (fun p => p.1-Real.exp u • p.2.2)
    (by fun_prop) (by fun_prop) (posteriorCopyLaw_first_noise_marginal μ u)
    (posteriorCopyLaw_second_noise_marginal μ u)
  have he (p : E × (E × E)) :
      (p.1-Real.exp u • p.2.1)-(p.1-Real.exp u • p.2.2) =
        Real.exp u • p.2.2-Real.exp u • p.2.1 := by abel
  simpa only [he, posteriorCopyNoiseInner] using h
end SqrtDiffusion.Channel
