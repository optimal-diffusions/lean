import SqrtDiffusion.Diffusion.BrownianClockCausalSuffix
import SqrtDiffusion.Algorithm.Execution.CorrectorPhysicalNoise
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.Execution
variable {ι : Type*} [Fintype ι] {eta h : ℝ} (heta : 0 < eta) (hh : 0 ≤ h)

/-- The literal transform commutes with restriction to any physical prefix. -/
theorem dampedClockPathTransform_prefix (r : Icc 0 h)
    (w : VectorPath 0 (correctorClock eta h) ι) :
    vectorPast r.property.2 (dampedClockPathTransform heta hh w) =
      dampedClockPathTransform heta r.property.1
        (vectorPast ((correctorClock_strictMono heta).monotone r.property.2) w) := by
  apply ContinuousMap.ext
  intro t
  let t' : Icc 0 h := ⟨t,t.property.1,t.property.2.trans r.property.2⟩
  change dampedClockPathTransform heta hh w t' =
    dampedClockPathTransform heta r.property.1
      (vectorPast ((correctorClock_strictMono heta).monotone r.property.2) w) t
  rw [dampedClockPathTransform_vector_apply,dampedClockPathTransform_vector_apply]
  have he (u : ℝ) (hu : u ∈ Icc 0 (r:ℝ)) :
      dampedClockVector heta hh w u =
        dampedClockVector heta r.property.1
          (vectorPast ((correctorClock_strictMono heta).monotone r.property.2) w) u := by
    have hu' : u ∈ Icc 0 h := ⟨hu.1,hu.2.trans r.property.2⟩
    simp only [dampedClockVector,projIcc_of_mem hh hu',projIcc_of_mem r.property.1 hu,
      physicalClockNode,vectorPast,forcingRestriction_apply]
  rw [he t t.property]
  congr 2
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le t.property.1] at hu
  exact he u ⟨hu.1,hu.2.trans t.property.2⟩
end SqrtDiffusion.Diffusion.Brownian
noncomputable section
set_option maxHeartbeats 800000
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
local notation "horizon" => correctorClock_nonneg heta hh
local notation "W" => noisePath hJ s h eta R z m stored score heta hh hR hz hm hp hscore
local notation "B" => physicalNoisePath hJ s h eta R z m stored score heta hh hR hz hm hp hscore

/-- Original raw Brownian history sampled at the deterministic physical clock. -/
def physicalHistoryFiltration : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ω) where
  seq r := brownianHistoryFiltration horizon (physicalClockNode heta hh r)
  mono' r t hrt := (brownianHistoryFiltration horizon).mono (by
    change correctorClock eta (projIcc 0 h hh (r:ℝ)) ≤ correctorClock eta (projIcc 0 h hh (t:ℝ))
    rw [projIcc_of_mem hh r.property,projIcc_of_mem hh t.property]
    exact (correctorClock_strictMono heta).monotone hrt)
  le' r := (brownianHistoryFiltration horizon).le _

/-- The complete physical-noise prefix is measurable in the original raw clock prefix. -/
theorem measurable_physicalNoisePath_prefix (r : Icc 0 h) :
    Measurable[physicalHistoryFiltration (H:=H) (ι:=ι) h eta heta hh r]
      (fun ω => vectorPast r.property.2 (B ω)) := by
  let cut := physicalClockNode heta hh r
  let : MeasurableSpace Ω := brownianHistoryFiltration horizon cut
  change Measurable (fun ω => vectorPast r.property.2 (B ω))
  have hWP : Measurable (fun ω =>
      vectorPast ((correctorClock_strictMono heta).monotone r.property.2) (W ω)) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    let u' : Icc 0 (correctorClock eta h) :=
      ⟨u,u.property.1,u.property.2.trans ((correctorClock_strictMono heta).monotone r.property.2)⟩
    have huc : u' ≤ cut := by
      change (u:ℝ) ≤ correctorClock eta (projIcc 0 h hh (r:ℝ))
      rw [projIcc_of_mem hh r.property]
      exact u.property.2
    exact ((stronglyAdapted_noisePath hJ s h eta R z m stored score heta hh hR hz hm hp hscore u').measurable).mono
      ((brownianHistoryFiltration horizon).mono huc) le_rfl
  have hpull := (measurable_dampedClockPathTransform heta r.property.1).comp hWP
  have he : (fun ω => vectorPast r.property.2 (B ω)) =
      (fun ω => dampedClockPathTransform heta r.property.1
        (vectorPast ((correctorClock_strictMono heta).monotone r.property.2) (W ω))) := by
    funext ω
    exact dampedClockPathTransform_prefix heta hh r (W ω)
  rw [he]
  exact hpull

theorem measurable_physicalNoisePath_at (r : Icc 0 h) :
    Measurable[physicalHistoryFiltration (H:=H) (ι:=ι) h eta heta hh r] (fun ω => B ω r) := by
  exact (ContinuousMap.measurable_eval ⟨r,r.property.1,le_rfl⟩).comp
    (measurable_physicalNoisePath_prefix hJ s h eta R z m stored score heta hh hR hz hm hp hscore r)

/-- Adaptedness is proved relative to the original raw filtration, rather than inferred from the marginal law. -/
theorem stronglyAdapted_physicalNoisePath :
    StronglyAdapted (physicalHistoryFiltration (H:=H) (ι:=ι) h eta heta hh) (fun t ω => B ω t) := by
  intro t
  exact (measurable_physicalNoisePath_at hJ s h eta R z m stored score heta hh hR hz hm hp hscore t).stronglyMeasurable
end SqrtDiffusion.Algorithm.Execution.CorrectorV3
