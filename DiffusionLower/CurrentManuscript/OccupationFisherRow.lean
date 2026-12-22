import SqrtDiffusion.November.CorrectedDriverPhysicalFisherRow

/-! The unscaled source Fisher inequality, with the same physical observation and cap 3q. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.November SqrtDiffusion.November.CorrectedDriver
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 650000

theorem occupation_actual_unscaled_fisher_row (μ : Measure E) [IsProbabilityMeasure μ]
    {D₀ η a b u rate q : ℝ} (hD₀ : 0≤D₀)
    (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D₀)
    (hη : 0<η) (hηHalf : η≤1/2) (hab : a≤b)
    (hu : 0<u) (hub : u≤b-a) (hr : 0≤rate) (hq : 0≤q) :
    let hη1 : η≤1 := hηHalf.trans (by norm_num)
    let P := (outputLaw μ a).prod (vectorPathLaw hab ι)
    let O := pathFisherSample μ hD₀ hm hη hη1 hab u
    let Y := FisherSample.energy μ (a+u) rate (3*q/2) ∘ O
    let J := FisherSample.fisher μ (a+u) rate (3*q/2) ∘ O
    let B := FisherSample.cost μ (a+u) 0 rate (3*q/2) ∘ O
    Integrable B P → (∫p,Y p ∂P)/2-(∫p,B p ∂P)/8≤∫p,J p ∂P := by
  intro hη1 P O Y J B iB
  let c := (1-η)^2
  have hc : 0<c := sq_pos_of_pos (by linarith)
  have hEq : FisherSample.cost μ (a+u) η rate (3*q/2) ∘ O=(fun p => c*B p) := by
    funext p
    simp only [Function.comp_apply,FisherSample.cost,sub_zero,one_pow,one_mul,c,B]
    ring
  have iScaled : Integrable (FisherSample.cost μ (a+u) η rate (3*q/2) ∘ O) P := by
    rw [hEq]
    exact iB.const_mul c
  have hh := physical_fisher_row μ hD₀ hm hη hη1 hab hu hub hr (by positivity : 0≤3*q/2) iScaled
  change c*(∫p,Y p ∂P)/2-
    (∫p,(FisherSample.cost μ (a+u) η rate (3*q/2) ∘ O) p ∂P)/8≤c*(∫p,J p ∂P) at hh
  rw [hEq,integral_const_mul] at hh
  change c*(∫p,Y p ∂P)/2-c*(∫p,B p ∂P)/8≤c*(∫p,J p ∂P) at hh
  exact (mul_le_mul_iff_right₀ hc).1 (by nlinarith only [hh])

end DiffusionLower.CurrentManuscript
