import DiffusionLower.CurrentManuscript.ExpectedCovariance

/-! The literal source-horizon expectation for the canonical reverse diffusion. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
open SqrtDiffusion.Channel SqrtDiffusion.Posterior SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
namespace DiffusionLower.CurrentManuscript
variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem expected_frobenius_occupation_canonical_horizon
    (μ : Measure E) [IsProbabilityMeasure μ] {D₀ T₀ η b δ D ell : ℝ}
    (hD₀ : 0≤D₀) (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D₀)
    (hT : 0<T₀) (hBudget : D₀≤T₀) (hη : 0≤η) (hδ : 0<δ)
    (hab : -log T₀/2≤b) (hb : b≤-log δ/2)
    (hD : intrinsicDimension (Fintype.card ι) δ μ.support≤D)
    (hEll : 1≤ell) (hDuration : b-(-log T₀/2)≤ell) :
    let P := (outputLaw μ (-log T₀/2)).prod (vectorPathLaw hab ι)
    let Z := fun t p => forcingExtension hab (reverseSolutionPath μ hD₀ hm hη hab p) t
    (∫p,(∫t in (-log T₀/2)..b,
      sqrt (frobeniusSq (channelCovarianceMatrix μ t (Z t p)))) ∂P)≤sqrt 513*sqrt D*ell := by
  intro P Z
  let Ω := E × VectorPath (-log T₀/2) b ι
  let _ : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hμ := memLp_prior_of_nn_moment μ hm
  have hMoment : (∫x,‖x‖^2 ∂μ)≤T₀ := (prior_norm_sq_integral_le μ hm hD₀).trans hBudget
  have hZ : Continuous (fun p : ℝ × Ω => Z p.1 p.2) := by
    change Continuous (fun p : ℝ × Ω =>
      reverseSolutionPath μ hD₀ hm hη hab p.2 (projIcc (-log T₀/2) b hab p.1))
    exact ((continuous_reverseSolutionPath μ hD₀ hm hη hab).comp continuous_snd).eval
      (continuous_projIcc.comp continuous_fst)
  apply expected_frobenius_occupation_horizon P μ hμ hT hMoment hδ hab hb hD hEll
    hDuration Z hZ.measurable
  intro t ht
  have hEq : Z t=(fun p => reverseSolutionPath μ hD₀ hm hη hab p ⟨t,ht⟩) := by
    funext p
    exact forcingExtension_of_mem hab _ ht
  rw [hEq]
  exact SqrtDiffusion.CurrentUpper.reverse_sde_channel_marginals μ hD₀ hm hη hab ⟨t,ht⟩

end DiffusionLower.CurrentManuscript
