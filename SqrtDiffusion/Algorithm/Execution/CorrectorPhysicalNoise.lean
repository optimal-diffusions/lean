import SqrtDiffusion.Algorithm.Execution.CorrectorRetardedTilt
import SqrtDiffusion.Diffusion.BrownianClockPathLaw

/-! # Full retained-label transport of the actual compensated physical noise

The actual v3 tilted law and original label are unchanged. This is a product-law
identity, with no new filtration or physical drift assertion.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : H → EuclideanSpace ℝ ι) (stored : H → CorrectorStored J ι)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
local notation "Ω" => H × VectorPath 0 (correctorClock eta h) ι
local notation "W" => noisePath hJ s h eta R z m stored score heta hh hR hz hm hp hscore
local notation "Q" => auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore

/-- The physical-interval noise is the literal clock transform of the actual compensated driver. -/
def physicalNoisePath (ω : Ω) : VectorPath 0 h ι := dampedClockPathTransform heta hh (W ω)

local notation "B" => physicalNoisePath hJ s h eta R z m stored score heta hh hR hz hm hp hscore

theorem measurable_physicalNoisePath : Measurable B := by
  have hW : Measurable W := by
    unfold noisePath
    exact measurable_brownianCompensatedPath _ _ _ _ _ _
  exact (measurable_dampedClockPathTransform heta hh).comp hW

/-- The entire original label and the entire transformed continuous path retain their exact
product law under the actual v3 tilt. Label independence is proved, not postulated. -/
theorem physicalNoisePath_joint_label_law (μ : Measure H) [IsProbabilityMeasure μ] :
    (Q μ).map (fun ω => (ω.1, B ω)) = μ.prod (vectorPathLaw hh ι) := by
  have hW : Measurable W := by
    unfold noisePath
    exact measurable_brownianCompensatedPath _ _ _ _ _ _
  have h := congrArg
    (fun ν : Measure (H × VectorPath 0 (correctorClock eta h) ι) =>
      ν.map (Prod.map id (dampedClockPathTransform heta hh)))
    (noisePath_joint_label_law hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ)
  rw [Measure.map_map (measurable_id.prodMap (measurable_dampedClockPathTransform heta hh))
      (measurable_fst.prodMk hW),
    ← Measure.map_prod_map μ _ measurable_id (measurable_dampedClockPathTransform heta hh),
    Measure.map_id, dampedClockPathTransform_law heta hh] at h
  exact h

/-- The clock transform retains the compensated driver's raw initial value pointwise. -/
theorem physicalNoisePath_initial (ω : Ω) :
    B ω ⟨0,le_rfl,hh⟩ = W ω ⟨0,le_rfl,correctorClock_nonneg heta hh⟩ :=
  dampedClockPathTransform_initial heta hh (W ω)
end SqrtDiffusion.Algorithm.Execution.CorrectorV3
