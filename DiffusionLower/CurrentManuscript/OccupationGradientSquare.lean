import SqrtDiffusion.November.PrefixPhysicalGradient
import SqrtDiffusion.November.CorrectedDriverChannelLaw

/-! Literal potential-gradient square integrability on the actual reverse experiment. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.November SqrtDiffusion.November.CorrectedDriver
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 750000

theorem occupation_actual_potential_gradient_memLp (μ : Measure E) [IsProbabilityMeasure μ]
    {D₀ η a b ε s : ℝ} (hD₀ : 0≤D₀)
    (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D₀)
    (hη : 0<η) (hab : a≤b) (hs : 0<s) (he : ε≠0) (hprec : s^2=1-ε) :
    let P := (outputLaw μ a).prod (vectorPathLaw hab ι)
    let Z := fun u p => forcingExtension hab (reverseSolutionPath μ hD₀ hm hη.le hab p) u
    MemLp (fun p : ℝ × (E × VectorPath a b ι) =>
      fderiv ℝ (occupationPotential μ ε s p.1) (Z p.1 p.2)) 2
        ((volume.restrict (Icc a b)).prod P) := by
  intro P Z
  have hVec := SamePathPrefix.gradient_two μ hD₀ hm hη.le hab ε s
    (physical_channel_marginal μ hD₀ hm hη hab)
  have hMap := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp_memLp' hVec
  have hμ := memLp_prior_of_nn_moment μ hm
  apply (memLp_congr_ae (ae_of_all _ fun p => ?_)).1 hMap
  exact (occupationPotential_hasFDerivAt μ hμ ε s p.1 hs he hprec (Z p.1 p.2)).fderiv.symm

theorem occupation_actual_potential_gradient_square_integrable (μ : Measure E) [IsProbabilityMeasure μ]
    {D₀ η a b ε s : ℝ} (hD₀ : 0≤D₀)
    (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D₀)
    (hη : 0<η) (hab : a≤b) (hs : 0<s) (he : ε≠0) (hprec : s^2=1-ε) :
    let P := (outputLaw μ a).prod (vectorPathLaw hab ι)
    let Z := fun u p => forcingExtension hab (reverseSolutionPath μ hD₀ hm hη.le hab p) u
    Integrable (fun p : ℝ × (E × VectorPath a b ι) =>
      ‖fderiv ℝ (occupationPotential μ ε s p.1) (Z p.1 p.2)‖^2)
        ((volume.restrict (Icc a b)).prod P) :=
  (occupation_actual_potential_gradient_memLp μ hD₀ hm hη hab hs he hprec).integrable_norm_pow'

end DiffusionLower.CurrentManuscript
