import SqrtDiffusion.November.CorrectedDriverPathEnergy

/-! The actual moving reverse-flow covector and the coefficient 4 in G46. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.November SqrtDiffusion.November.CorrectedDriver
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 650000

theorem occupation_actual_reverse_covector_ode (μ : Measure E) [IsProbabilityMeasure μ]
    {D η a b : ℝ} (hD : 0≤D) (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D)
    (hη : 0<η) (hη1 : η≤1) (hab : a≤b) (x : VectorPath a b ι) :
    let w := fun u => pathCovector μ hD hm hη hη1 hab u x
    let z := fun u : ℝ => forcingExtension hab x (a+u)
    Continuous w ∧ w 0=0 ∧ ∀u∈Icc 0 (b-a),
      HasDerivWithinAt w (physicalSpeedGradient μ (a+u) (z u)-η • w u-
        (1-η) • posteriorCovariance μ (a+u) (z u) (w u)) (Icc 0 (b-a)) u := by
  intro w z
  obtain ⟨cw,hw,dw⟩ := pathCovector_ode μ hD hm hη hη1 hab x
  refine ⟨cw,hw,fun u hu => (dw u hu).congr_deriv ?_⟩
  simp only [spatialLinear,sub_apply,smul_apply,ContinuousLinearMap.id_apply]
  module

theorem occupation_actual_reverse_covector_energy (μ : Measure E) [IsProbabilityMeasure μ]
    {D η a b : ℝ} (hD : 0≤D) (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D)
    (hη : 0<η) (hηHalf : η≤1/2) (hab : a≤b) (x : VectorPath a b ι)
    (r : ℝ) (hr : r∈Icc 0 (b-a)) :
    let hη1 : η≤1 := hηHalf.trans (by norm_num)
    let w := fun u => pathCovector μ hD hm hη hη1 hab u x
    let z := fun u : ℝ => forcingExtension hab x (a+u)
    (∫u in (0:ℝ)..r,⟪w u,posteriorCovariance μ (a+u) (z u) (w u)⟫_ℝ)≤
      4*(∫u in (0:ℝ)..r,physicalOccupationGamma μ (a+u) (z u)) := by
  intro hη1 w z
  have hh := pathCovector_energy μ hD hm hη hη1 hab x r hr
  change (∫u in (0:ℝ)..r,(1-η)^2*⟪w u,posteriorCovariance μ (a+u) (z u) (w u)⟫_ℝ)≤_ at hh
  rw [intervalIntegral.integral_const_mul] at hh
  have hNonneg : 0≤∫u in (0:ℝ)..r,⟪w u,posteriorCovariance μ (a+u) (z u) (w u)⟫_ℝ :=
    intervalIntegral.integral_nonneg hr.1 (fun u _ => by
      rw [real_inner_comm]
      exact posteriorCovariance_nonneg μ (a+u) (z u) (w u))
  have hCoeff : 1≤4*(1-η)^2 := by nlinarith [sq_nonneg η]
  have hLower := mul_le_mul_of_nonneg_right hCoeff hNonneg
  nlinarith only [hh,hLower]

end DiffusionLower.CurrentManuscript
