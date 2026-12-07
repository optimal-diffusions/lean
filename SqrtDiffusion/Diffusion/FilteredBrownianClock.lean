import SqrtDiffusion.Diffusion.FilteredBrownianPath
import SqrtDiffusion.Algorithm.Execution.CorrectorPhysicalFutureLaw
import SqrtDiffusion.Algorithm.Execution.CorrectorPhysicalAdapted

/-! The literal exponential-clock path transform preserves Brownian motion
relative to the original filtration sampled at the actual deterministic clock.
The full future law is derived from the original future independence. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
open SqrtDiffusion.Algorithm.Execution
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {alpha h : ℝ}

/-- The original filtration at the genuine physical clock, without completion
or a change to the underlying probability space. -/
def clockedFiltration (halpha : 0<alpha) (_hh : 0≤h)
    (F : Filtration (Icc (0 : ℝ) (correctorClock alpha h)) (inferInstance : MeasurableSpace Ω)) :
    Filtration (Icc (0 : ℝ) h) (inferInstance : MeasurableSpace Ω) where
  seq t := F (physicalClockCut halpha t)
  mono' _s _t hst := F.mono ((correctorClock_strictMono halpha).monotone hst)
  le' _t := F.le _

/-- The actual clocked transform is Brownian in the clocked ORIGINAL filtration.
Adaptation follows by exact prefix restriction; entire future independence
follows by the exact measurable suffix map applied to the original future law. -/
theorem IsFilteredBrownianPath.dampedClockPathTransform
    (halpha : 0<alpha) (hh : 0≤h)
    {F : Filtration (Icc (0 : ℝ) (correctorClock alpha h)) (inferInstance : MeasurableSpace Ω)}
    {Q : Measure Ω} {B : Ω → VectorPath 0 (correctorClock alpha h) ι}
    (hB : IsFilteredBrownianPath (correctorClock_nonneg halpha hh) F Q B) :
    IsFilteredBrownianPath hh (clockedFiltration halpha hh F) Q
      (fun omega => Brownian.dampedClockPathTransform halpha hh (B omega)) := by
  refine ⟨hB.probability,(measurable_dampedClockPathTransform halpha hh).comp hB.measurable,?_,?_,?_⟩
  · intro r
    have hBadapted := hB.adapted
    let cut := physicalClockCut halpha r
    let : MeasurableSpace Ω := F cut
    have hP : Measurable (fun omega =>
        vectorPast ((correctorClock_strictMono halpha).monotone r.property.2) (B omega)) := by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro u
      let u' : Icc (0 : ℝ) (correctorClock alpha h) :=
        ⟨u,u.property.1,u.property.2.trans ((correctorClock_strictMono halpha).monotone r.property.2)⟩
      exact (hBadapted u').measurable.mono (F.mono (show u'≤cut from u.property.2)) le_rfl
    have hm := (measurable_dampedClockPathTransform halpha r.property.1).comp hP
    have he : (fun omega => vectorPast r.property.2
        (Brownian.dampedClockPathTransform halpha hh (B omega))) =
        (fun omega => Brownian.dampedClockPathTransform halpha r.property.1
          (vectorPast ((correctorClock_strictMono halpha).monotone r.property.2) (B omega))) := by
      funext omega
      exact dampedClockPathTransform_prefix halpha hh r (B omega)
    change Measurable (fun omega => Brownian.dampedClockPathTransform halpha r.property.1
      (vectorPast ((correctorClock_strictMono halpha).monotone r.property.2) (B omega))) at hm
    rw [← he] at hm
    exact ((ContinuousMap.measurable_eval ⟨r,r.property.1,le_rfl⟩).comp hm).stronglyMeasurable
  · filter_upwards [hB.initial] with omega hi
    rw [dampedClockPathTransform_initial,hi]
  · intro r A hA
    let cut := physicalClockCut halpha r
    have hfuture : Measurable (fun omega => vectorFuture cut.property.1 cut.property.2 (B omega)) :=
      (measurable_vectorFuture cut.property.1 cut.property.2).comp hB.measurable
    have he := congrArg (Measure.map (physicalSuffixTransform halpha hh r)) (hB.future cut A hA)
    rw [Measure.map_map (measurable_physicalSuffixTransform halpha hh r) hfuture,
      Measure.map_smul _ (measurable_physicalSuffixTransform halpha hh r).aemeasurable,
      physicalSuffixTransform_law halpha hh r] at he
    simpa only [Function.comp_def,physicalSuffixTransform_vectorFuture] using he

end SqrtDiffusion.Diffusion
