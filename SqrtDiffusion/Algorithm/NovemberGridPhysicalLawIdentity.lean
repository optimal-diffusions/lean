import SqrtDiffusion.Algorithm.NovemberGridAnalyticPanelInput

/-! Identify the *joint* grid-and-tape law in the executed comparison with
the clamped exact reverse history used for the physical visit cap. -/

open MeasureTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.V3Sampler
open scoped ENNReal

noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

universe u v
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Literal law identity, before taking marginals or selecting visits. The
Brownian sample, initial draw, uniform times and original tape are identical. -/
theorem analyticPanelGridLaw_prod_eq_reverseHistory (prior : Measure E)
    [IsProbabilityMeasure prior] {D η a b : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
    (hη : 0 ≤ η) (hab : a ≤ b) (N : ℕ)
    {Ξ : Type v} [MeasurableSpace Ξ] (T : Measure (ℕ → Ξ)) :
    (analyticPanelGridLaw prior hD hm hη hab N).prod T =
      (((Channel.outputLaw prior a).prod (vectorPathLaw hab ι)).map
        (fun ω (i : Site N) =>
          reverseHistoryValue prior hD hm hη hab (id : E → E)
            (projIcc a b hab (physicalTime a ((b-a)/(N : ℝ)) i)) ω)).prod T := by
  rfl

/-- Width supplied by the paper, with dependent path endpoints transported
along the literal identity rather than by a new coupling. -/
theorem analyticPanelGridLaw_prod_eq_reverseHistory_width (prior : Measure E)
    [IsProbabilityMeasure prior] {D η a b U : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
    (hη : 0 ≤ η) (hab : a ≤ b) (hend : b = a + U) (N : ℕ)
    {Ξ : Type v} [MeasurableSpace Ξ] (T : Measure (ℕ → Ξ)) :
    (analyticPanelGridLaw prior hD hm hη hab N).prod T =
      (((Channel.outputLaw prior a).prod (vectorPathLaw hab ι)).map
        (fun ω (i : Site N) =>
          reverseHistoryValue prior hD hm hη hab (id : E → E)
            (projIcc a b hab (physicalTime a (U / (N : ℝ)) i)) ω)).prod T := by
  have hwidth : b-a = U := by linarith only [hend]
  simpa only [hwidth] using
    analyticPanelGridLaw_prod_eq_reverseHistory prior hD hm hη hab N T

end SqrtDiffusion.NovemberGridPadding.SinglePath
