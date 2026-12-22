import DiffusionLower.CurrentManuscript.OccupationClippedAE
import SqrtDiffusion.November.CorrectedDriverFrozenCovector

/-! Actual a.e. spatial derivatives for the frozen history used in source integration by parts. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.November SqrtDiffusion.November.CorrectedDriver
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem occupation_frozen_clipped_derivative_ae (μ : Measure E) [IsProbabilityMeasure μ]
    {D₀ η a b rate q : ℝ} (hD₀ : 0≤D₀)
    (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D₀)
    (hη : 0≤η) (hη1 : η≤1) (hab : a≤b)
    (ξ : C(unitInterval,E)) (hr : 0≤rate) (hq : 0≤q) :
    let S := fun z => frozenWeightMass μ hD₀ hm hη hη1 hab (z,ξ)
    let w := fun z => frozenPrefixCovector μ hD₀ hm hη hη1 hab (z,ξ)
    let W := fun z => exp (min (rate*S z) (3*q))
    ∀ᵐz∂outputLaw μ b,DifferentiableAt ℝ W z ∧ ∀i,
      HasLineDerivAt ℝ W ((if rate*S z<3*q then rate*exp (rate*S z) else 0)*
        ⟪w z,EuclideanSpace.basisFun ι ℝ i⟫_ℝ) z (EuclideanSpace.basisFun ι ℝ i) := by
  intro S w W
  have sp z : 0≤S z := mul_nonneg (sub_nonneg.2 hab)
    (intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sqrt_nonneg _))
  have hAE := occupation_clipped_actual_derivative_ae μ b S sp hr hq
    (frozen_mass_lipschitz_ball μ hD₀ hm hη hη1 hab ξ)
  filter_upwards [hAE] with z hz
  refine ⟨hz.1,fun i => hz.2 _ _ ?_⟩
  exact frozenPrefixCovector_basis μ hD₀ hm hη hη1 hab ξ z i

end DiffusionLower.CurrentManuscript
