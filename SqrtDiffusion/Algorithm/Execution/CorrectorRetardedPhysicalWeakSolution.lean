import SqrtDiffusion.Algorithm.Execution.CorrectorPhysicalEquation
import SqrtDiffusion.Algorithm.Execution.CorrectorPhysicalAdapted
import SqrtDiffusion.Algorithm.Execution.CorrectorPhysicalFutureLaw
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
local notation "Z" => physicalState hJ s h eta z m stored heta hh
local notation "F" => physicalHistoryFiltration (H:=H) (ι:=ι) h eta heta hh

omit [MeasurableSpace H] in
/-- Continuity of the literal physical state, directly from the guide and raw coordinate path. -/
theorem continuous_physicalState (ω : Ω) : Continuous (Z ω) := by
  have hn : Continuous (fun t : Icc 0 h => physicalClockNode heta hh (t:ℝ)) :=
    (((continuous_correctorClock eta).comp
      (continuous_subtype_val.comp continuous_projIcc)).subtype_mk _).comp continuous_subtype_val
  have ha : Continuous (fun t : Icc 0 h => Real.exp (-eta*(t:ℝ))) := by fun_prop
  exact ((continuous_correctorGuide hJ s h eta (z ω.1) (m ω.1) (stored ω.1)).comp
    (by fun_prop)).add
    (ha.smul
      ((ω.2.continuous.comp hn).const_smul (Real.sqrt (2*eta))))

include hz hm hp in
/-- Adaptedness of the state is proved independently from noise adaptedness. -/
theorem measurable_physicalState_at (t : Icc 0 h) :
    Measurable[F t] (fun ω => Z ω t) := by
  let cut := physicalClockNode heta hh t
  let : MeasurableSpace Ω := brownianHistoryFiltration horizon cut
  change Measurable (fun ω => Z ω t)
  have hG := measurable_correctorGuide hJ s h eta
    (measurable_label_at (ι:=ι) horizon cut z hz) (measurable_label_at (ι:=ι) horizon cut m hm)
    (measurable_label_at (ι:=ι) horizon cut stored hp) (measurable_const (a := s + (t:ℝ)))
  have hY := (measurable_brownianValue_at (H:=H) (ι:=ι) horizon (s:=cut) (t:=cut) le_rfl).const_smul
    (Real.sqrt (2*eta))
  exact hG.add (hY.const_smul (Real.exp (-eta*(t:ℝ))))

include hz hm hp in
theorem stronglyAdapted_physicalState : StronglyAdapted F (fun t ω => Z ω t) := by
  intro t
  exact (measurable_physicalState_at hJ s h eta z m stored heta hh hz hm hp t).stronglyMeasurable

/-- The actual physical state as a continuous path, retaining every raw path value. -/
def physicalStatePath (ω : Ω) : VectorPath 0 h ι := ⟨Z ω,continuous_physicalState hJ s h eta z m stored heta hh ω⟩

include hz hm hp in
theorem measurable_physicalStatePath : Measurable (physicalStatePath hJ s h eta z m stored heta hh) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (measurable_physicalState_at hJ s h eta z m stored heta hh hz hm hp t).mono ((F).le t) le_rfl
end SqrtDiffusion.Algorithm.Execution.CorrectorV3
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
local notation "F" => physicalHistoryFiltration (H:=H) (ι:=ι) h eta heta hh
local notation "Z" => physicalState hJ s h eta z m stored heta hh
local notation "B" => physicalNoisePath hJ s h eta R z m stored score heta hh hR hz hm hp hscore
local notation "Q" => auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore
local notation "b" => physicalDrift hJ s h eta R z m stored score heta hh

/-- Concrete weak-solution certificate for the pinned bounded retarded construction.
All laws, paths, initial labels and drift integrals are the actual definitions.
The certificate asserts no uniqueness, localization or executable finalizer. -/
structure RetardedPhysicalWeakSolution (μ : Measure H) [IsProbabilityMeasure μ] : Prop where
  probability : IsProbabilityMeasure (Q μ)
  continuous_state : ∀ ω : Ω, Continuous (Z ω)
  adapted_state : StronglyAdapted F (fun t ω => Z ω t)
  adapted_noise : StronglyAdapted F (fun t ω => B ω t)
  label_noise_law : (Q μ).map (fun ω => (ω.1,B ω)) = μ.prod (vectorPathLaw hh ι)
  future_noise_law : ∀ (r : Icc 0 h) (A : Set Ω), MeasurableSet[F r] A →
    ((Q μ).restrict A).map (fun ω => vectorFuture r.property.1 r.property.2 (B ω)) =
      Q μ A • vectorPathLaw r.property.2 ι
  initial_state : ∀ᵐ ω ∂Q μ, Z ω ⟨0,le_rfl,hh⟩ = z ω.1
  integrable_drift : ∀ (ω : Ω) (t : Icc 0 h), IntervalIntegrable (b ω) volume 0 t
  integral_equation : ∀ (ω : Ω) (t : Icc 0 h),
    Z ω t = z ω.1 + Real.sqrt (2*eta) • B ω t + ∫ u in 0..(t:ℝ), b ω u

/-- The actual tilted model supplies the full certificate; no weak-solution premise is assumed. -/
theorem retardedPhysicalWeakSolution (μ : Measure H) [IsProbabilityMeasure μ] :
    RetardedPhysicalWeakSolution hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ := by
  refine {
    probability := isProbabilityMeasure_auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
    continuous_state := continuous_physicalState hJ s h eta z m stored heta hh
    adapted_state := stronglyAdapted_physicalState hJ s h eta z m stored heta hh hz hm hp
    adapted_noise := stronglyAdapted_physicalNoisePath hJ s h eta R z m stored score heta hh hR hz hm hp hscore
    label_noise_law := physicalNoisePath_joint_label_law hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
    future_noise_law := ?_
    initial_state := physicalState_initial_ae hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
    integrable_drift := intervalIntegrable_physicalDrift hJ s h eta R z m stored score heta hh hR hz hm hp hscore
    integral_equation := physicalState_integralEquation hJ s h eta R z m stored score heta hh hR hz hm hp hscore }
  intro r A hA
  have hcut : physicalClockNode heta hh r = physicalClockCut heta r := by
    apply Subtype.ext
    simp [physicalClockNode,projIcc_of_mem hh r.property]
  have hA' : MeasurableSet[brownianHistoryFiltration (correctorClock_nonneg heta hh)
      (physicalClockCut heta r)] A := by
    change MeasurableSet[brownianHistoryFiltration (correctorClock_nonneg heta hh)
      (physicalClockNode heta hh r)] A at hA
    rw [hcut] at hA
    exact hA
  exact physicalNoisePath_restricted_future_law hJ s h eta R z m stored score
    heta hh hR hz hm hp hscore μ r A hA'
end SqrtDiffusion.Algorithm.Execution.CorrectorV3
