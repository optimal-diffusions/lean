import SqrtDiffusion.Algorithm.NovemberGridPhysicalException
import SqrtDiffusion.November.PhysicalVisitOverflowCharge

/-! The physical visit cap is consumed on the executable panel measure
with its unmodified shared tape. Both conventions for the cap round
have the same timeout event. -/
open MeasureTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal

noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.November.CorrectedDriver

universe u
variable {ι A Ξ : Type u} [Fintype ι] [MeasurableSpace Ξ]
local notation "E" => EuclideanSpace ℝ ι

/-- Exact identity on the law used by Fan’s proved charge and the sampler’s
capped physical comparison. It preserves the same random tape variable. -/
theorem analyticPanelGridLaw_prod_eq_uniformReverseGridLaw
    (prior : Measure E) [IsProbabilityMeasure prior]
    {D η a b : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hη : 0 ≤ η) (hab : a ≤ b) (N : ℕ) (T : Measure (ℕ → Ξ)) :
    (analyticPanelGridLaw prior hD hm hη hab N).prod T =
      (uniformReverseGridLaw prior hD hm hη hab N).prod T :=
  analyticPanelGridLaw_prod_eq_reverseHistory prior hD hm hη hab N T

theorem exact_visit_cap_charge_on_analyticPanel
    {N J : ℕ} (prior : Measure E) [IsProbabilityMeasure prior]
    {D η a b ξ exc : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hη : 0 ≤ η) (hab : a ≤ b) (T : Measure (ℕ → Ξ))
    (Dr : State N E × Ξ → Draw J A) (pad : Draw J A) (M : ℕ)
    (hcap : 4*((uniformReverseGridLaw prior hD hm hη hab N).prod T).real
      {v | siteRun Dr pad v M ≠ terminal N} ≤ 4*exc+8*ξ^2) :
    4*((analyticPanelGridLaw prior hD hm hη hab N).prod T).real
      {v | siteRun Dr pad v (min M N) ≠ terminal N} ≤ 4*exc+8*ξ^2 := by
  have hEvent : {v | siteRun Dr pad v M ≠ terminal N} =
      {v | siteRun Dr pad v (min M N) ≠ terminal N} :=
    siteRun_cap_event_eq Dr pad M
  rw [analyticPanelGridLaw_prod_eq_uniformReverseGridLaw prior hD hm hη hab N T, ← hEvent]
  exact hcap

end SqrtDiffusion.NovemberGridPadding.SinglePath
