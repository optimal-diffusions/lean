import SqrtDiffusion.Algorithm.NovemberGridPhysicalLawIdentity

open MeasureTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.V3Sampler
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
universe u v
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem prod_map_same_tape_real_apply {Ω Y T : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace T]
    (P : Measure Ω) [SFinite P] (τ : Measure T) [SFinite τ] {grid : Ω → Y}
    (hg : Measurable grid) (B : Set (Y × T)) (hB : MeasurableSet B) :
    ((P.map grid).prod τ).real B = (P.prod τ).real (Prod.map grid id ⁻¹' B) := by
  have hEq : (P.map grid).prod τ = (P.prod τ).map (Prod.map grid id) := by
    simpa only [Measure.map_id] using
      Measure.map_prod_map P τ hg (measurable_id : Measurable (id : T → T))
  unfold Measure.real
  rw [hEq, Measure.map_apply (hg.prodMap measurable_id) hB]

set_option maxHeartbeats 700000 in
/-- The common measurable exception on grid samples pulls back with exactly
the same mass on the physical reverse path and unchanged tape. -/
theorem analyticPanelGridLaw_real_eq_sampled_preimage (prior : Measure E)
    [IsProbabilityMeasure prior] {D η a b : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
    (hη : 0 ≤ η) (hab : a ≤ b) (N : ℕ)
    {Ξ : Type v} [MeasurableSpace Ξ] (T : Measure (ℕ → Ξ)) [IsProbabilityMeasure T]
    (B : Set (Path N E × (ℕ → Ξ))) (hB : MeasurableSet B) :
    let Z := panelProc prior hD hm hη hab (id : E → E)
    let grid := sampleGrid (uniformClock (N := N) a b) Z
    ((analyticPanelGridLaw prior hD hm hη hab N).prod T).real B =
      ((analyticPanelBase prior hab).prod T).real (Prod.map grid id ⁻¹' B) := by
  intro Z grid
  let M := panelPathMarkov prior hD hm hη hab (Channel.outputLaw prior a) (id : E → E) measurable_id
  have hZ : ∀ t, Measurable (Z t) := M.measurable_Zp_at
  have hg : Measurable grid := measurable_sampleGrid (uniformClock (N := N) a b) Z hZ
  change (((analyticPanelBase prior hab).map grid).prod T).real B = _
  exact prod_map_same_tape_real_apply (analyticPanelBase prior hab) T (grid := grid) hg B hB

end SqrtDiffusion.NovemberGridPadding.SinglePath
