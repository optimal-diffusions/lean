import SqrtDiffusion.November.PersistenceLinearVariation

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The endomorphism system corresponding to left composition by the
time-dependent covariance coefficient. -/
theorem persistence_variational_system {H : ℝ} (hH : 0≤H) (C : ℝ→E→L[ℝ]E) (cc : Continuous C) :
    ∃ J : ℝ → E →L[ℝ] E, J 0=ContinuousLinearMap.id ℝ E ∧
      ∀ t∈Icc 0 H,HasDerivWithinAt J ((C t).comp (J t)) (Icc 0 H) t := by
  let A := fun t => ContinuousLinearMap.compL ℝ E E E (C t)
  obtain ⟨J,init,der⟩ := persistence_linear_variation A hH
    (((ContinuousLinearMap.compL ℝ E E E).continuous.comp cc).continuousOn) (ContinuousLinearMap.id ℝ E)
  exact ⟨J,init,der⟩

end SqrtDiffusion.November
