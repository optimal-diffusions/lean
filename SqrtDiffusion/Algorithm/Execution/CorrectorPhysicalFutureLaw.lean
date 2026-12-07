import SqrtDiffusion.Diffusion.BrownianClockCausalSuffix
import SqrtDiffusion.Algorithm.Execution.CorrectorPhysicalNoise
import SqrtDiffusion.Diffusion.BrownianCompensatedFutureLaw
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.Execution
variable {ι : Type*} [Fintype ι] {eta h : ℝ} (heta : 0 < eta) (hh : 0 ≤ h)
variable (r : Icc 0 h)
local notation "c" => correctorClock eta
abbrev physicalClockCut : Icc 0 (c h) :=
  ⟨c r, correctorClock_nonneg heta r.property.1,
    (correctorClock_strictMono heta).monotone r.property.2⟩
local notation "cr" => physicalClockCut heta r
local notation "horizon" => correctorClock_nonneg heta hh

def clockSuffixExtension (v : VectorPath (c r) (c h) ι) : VectorPath 0 (c h) ι :=
  ⟨fun t => v (projIcc (c r) (c h) (cr).property.2 t),
    v.continuous.comp (continuous_projIcc.comp continuous_subtype_val)⟩

theorem measurable_clockSuffixExtension : Measurable (clockSuffixExtension (ι:=ι) heta r) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ContinuousMap.measurable_eval _

def physicalSuffixTransform (v : VectorPath (c r) (c h) ι) : VectorPath r h ι :=
  vectorFuture r.property.1 r.property.2
    (dampedClockPathTransform heta hh (clockSuffixExtension heta r v))

theorem measurable_physicalSuffixTransform : Measurable (physicalSuffixTransform (ι:=ι) heta hh r) :=
  (measurable_vectorFuture r.property.1 r.property.2).comp
    ((measurable_dampedClockPathTransform heta hh).comp (measurable_clockSuffixExtension heta r))

theorem physicalSuffixTransform_vectorFuture (w : VectorPath 0 (c h) ι) :
    physicalSuffixTransform heta hh r (vectorFuture (cr).property.1 (cr).property.2 w) =
      vectorFuture r.property.1 r.property.2 (dampedClockPathTransform heta hh w) := by
  let v := vectorFuture (cr).property.1 (cr).property.2 w
  let e := clockSuffixExtension heta r v
  have hcr : physicalClockNode heta hh r = cr := by
    apply Subtype.ext
    simp [physicalClockNode,projIcc_of_mem hh r.property]
  have he (u : ℝ) (hu : u ∈ Icc (r:ℝ) h) :
      e (physicalClockNode heta hh u) = w (physicalClockNode heta hh u) - w cr := by
    have hu0 : u ∈ Icc 0 h := ⟨r.property.1.trans hu.1,hu.2⟩
    have hc : c u ∈ Icc (c r) (c h) :=
      ⟨(correctorClock_strictMono heta).monotone hu.1,
        (correctorClock_strictMono heta).monotone hu.2⟩
    simp only [e,clockSuffixExtension,ContinuousMap.coe_mk,
      physicalClockNode,projIcc_of_mem hh hu0]
    rw [projIcc_of_mem (show c r ≤ c h from (cr).property.2) hc]
    rfl
  have he0 : e cr = 0 := by
    have H := he r ⟨le_rfl,r.property.2⟩
    simpa only [hcr,sub_self] using H
  apply ContinuousMap.ext
  intro t
  let t' : Icc 0 h := ⟨t,r.property.1.trans t.property.1,t.property.2⟩
  change dampedClockPathTransform heta hh e t' - dampedClockPathTransform heta hh e r =
    dampedClockPathTransform heta hh w t' - dampedClockPathTransform heta hh w r
  rw [dampedClockPathTransform_suffix heta hh e r t' t.property.1,
      dampedClockPathTransform_suffix heta hh w r t' t.property.1,hcr,he0,sub_zero,
      he t ⟨t.property.1,t.property.2⟩]
  congr 2
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le (show (r:ℝ) ≤ (t:ℝ) from t.property.1)] at hu
  dsimp only
  rw [he u ⟨hu.1,hu.2.trans t.property.2⟩,sub_zero]
theorem vectorPathLaw_map_future {a b q : ℝ} (haq : a ≤ q) (hqb : q ≤ b) :
    (vectorPathLaw (haq.trans hqb) ι).map (vectorFuture haq hqb) = vectorPathLaw hqb ι := by
  have H := congrArg (Measure.map Prod.snd) (vectorPathLaw_cut (ι:=ι) haq hqb)
  rw [Measure.map_map measurable_snd
    ((measurable_vectorPast hqb).prodMk (measurable_vectorFuture haq hqb)),
    Measure.map_snd_prod,measure_univ,one_smul] at H
  exact H

theorem physicalSuffixTransform_law :
    (vectorPathLaw (cr).property.2 ι).map (physicalSuffixTransform heta hh r) =
      vectorPathLaw r.property.2 ι := by
  calc
    _ = (vectorPathLaw horizon ι).map (fun w => physicalSuffixTransform heta hh r
        (vectorFuture (cr).property.1 (cr).property.2 w)) := by
      rw [← vectorPathLaw_map_future (cr).property.1 (cr).property.2,
        Measure.map_map (measurable_physicalSuffixTransform heta hh r)
          (measurable_vectorFuture (cr).property.1 (cr).property.2)]
      rfl
    _ = (vectorPathLaw horizon ι).map (fun w => vectorFuture r.property.1 r.property.2
        (dampedClockPathTransform heta hh w)) := by
      congr 1
      funext w
      exact physicalSuffixTransform_vectorFuture heta hh r w
    _ = ((vectorPathLaw horizon ι).map (dampedClockPathTransform heta hh)).map
        (vectorFuture r.property.1 r.property.2) := by
      rw [Measure.map_map (measurable_vectorFuture r.property.1 r.property.2)
        (measurable_dampedClockPathTransform heta hh)]
      rfl
    _ = _ := by
      rw [dampedClockPathTransform_law heta hh,vectorPathLaw_map_future]

end SqrtDiffusion.Diffusion.Brownian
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
local notation "horizon" => correctorClock_nonneg heta hh
local notation "W" => noisePath hJ s h eta R z m stored score heta hh hR hz hm hp hscore
local notation "B" => physicalNoisePath hJ s h eta R z m stored score heta hh hR hz hm hp hscore
local notation "Q" => auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore

/-- Exact independence from each original raw-history event, retaining its actual tilted mass. -/
theorem physicalNoisePath_restricted_future_law (μ : Measure H) [IsProbabilityMeasure μ]
    (r : Icc 0 h) (A : Set Ω)
    (hA : MeasurableSet[brownianHistoryFiltration horizon (physicalClockCut heta r)] A) :
    ((Q μ).restrict A).map (fun ω => vectorFuture r.property.1 r.property.2 (B ω)) =
      Q μ A • vectorPathLaw r.property.2 ι := by
  let : IsProbabilityMeasure (Q μ) := isProbabilityMeasure_auxiliaryTilt hJ s h eta R z m stored score
    heta hh hR hz hm hp hscore μ
  let cut := physicalClockCut heta r
  have hW : Measurable W := measurable_brownianCompensatedPath _ _ _ _ _ _
  have hf : Measurable (fun ω => vectorFuture cut.property.1 cut.property.2 (W ω)) :=
    (measurable_vectorFuture cut.property.1 cut.property.2).comp hW
  have H := congrArg (Measure.map (physicalSuffixTransform heta hh r))
    (noisePath_restricted_future_law hJ s h eta R z m stored score
      heta hh hR hz hm hp hscore μ cut A hA)
  rw [Measure.map_map (measurable_physicalSuffixTransform heta hh r) hf,
    Measure.map_smul _ (measurable_physicalSuffixTransform heta hh r).aemeasurable,
    physicalSuffixTransform_law heta hh r] at H
  simpa only [Function.comp_def,physicalSuffixTransform_vectorFuture,physicalNoisePath] using H

/-- Joint law of the complete original raw prefix and the complete physical future increments. -/
theorem physicalNoisePath_joint_rawPrefix_future_law (μ : Measure H) [IsProbabilityMeasure μ]
    (r : Icc 0 h) :
    (Q μ).map (fun ω => (prefixObservation (physicalClockCut heta r) ω,
      vectorFuture r.property.1 r.property.2 (B ω))) =
    ((Q μ).map (prefixObservation (physicalClockCut heta r))).prod (vectorPathLaw r.property.2 ι) := by
  let : IsProbabilityMeasure (Q μ) := isProbabilityMeasure_auxiliaryTilt hJ s h eta R z m stored score
    heta hh hR hz hm hp hscore μ
  let cut := physicalClockCut heta r
  have hW : Measurable W := measurable_brownianCompensatedPath _ _ _ _ _ _
  have hjoint := brownianCompensatedPath_joint_future_law horizon μ
    (brownianCoefficient hJ s h eta R z m stored score)
    (isProgressive_brownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore)
    (div_nonneg hR (Real.sqrt_nonneg (2*eta)))
    (norm_brownianCoefficient_le hJ s h eta R z m stored score heta hR) 1 cut
  change (Q μ).map (fun ω => (prefixObservation cut ω,
    vectorFuture cut.property.1 cut.property.2 (W ω))) =
      ((Q μ).map (prefixObservation cut)).prod (vectorPathLaw cut.property.2 ι) at hjoint
  have hpref : Measurable (prefixObservation cut (H:=H) (ι:=ι)) := by
    exact measurable_prefixObservation cut
  have hf : Measurable (fun ω => vectorFuture cut.property.1 cut.property.2 (W ω)) :=
    (measurable_vectorFuture cut.property.1 cut.property.2).comp hW
  have ht := (measurable_id : Measurable (id : H × VectorPath 0 cut ι → H × VectorPath 0 cut ι)).prodMap
    (measurable_physicalSuffixTransform (ι:=ι) heta hh r)
  have HH := congrArg (Measure.map (Prod.map id (physicalSuffixTransform heta hh r))) hjoint
  rw [Measure.map_map ht (hpref.prodMk hf),
    ← Measure.map_prod_map _ _ measurable_id (measurable_physicalSuffixTransform heta hh r),
    Measure.map_id,physicalSuffixTransform_law heta hh r] at HH
  simpa only [Function.comp_def,Prod.map_apply,id_eq,
    physicalSuffixTransform_vectorFuture,physicalNoisePath] using HH
end SqrtDiffusion.Algorithm.Execution.CorrectorV3
