import SqrtDiffusion.Diffusion.ReverseAdapted
import SqrtDiffusion.Diffusion.BrownianHistoryIndependence

/-! # Full earlier-record freshness and one common event for the actual reverse equation -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
open scoped ENNReal
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}

def reverseNoiseValue (eta : ℝ) (t : Icc a b) (ω : H × VectorPath a b ι) : EuclideanSpace ℝ ι :=
  Real.sqrt (2*eta) • brownianValue t ω

theorem adapted_reverseNoiseValue (hab : a≤b) (eta : ℝ) :
    Adapted (brownianHistoryFiltration hab) (reverseNoiseValue (H := H) (ι := ι) eta) :=
  fun t => (adapted_brownianValue hab t).const_smul (Real.sqrt (2*eta))

theorem isStronglyProgressive_reverseNoiseValue (hab : a≤b) (eta : ℝ) :
    IsStronglyProgressive (brownianHistoryFiltration hab) (reverseNoiseValue (H := H) (ι := ι) eta) :=
  (adapted_reverseNoiseValue hab eta).stronglyAdapted.isStronglyProgressive_of_continuous
    (fun ω => (continuous_brownianValue ω).const_smul (Real.sqrt (2*eta)))

theorem isProgressive_reverseNoiseValue (hab : a≤b) (eta : ℝ) :
    IsProgressive (brownianHistoryFiltration hab) (reverseNoiseValue (H := H) (ι := ι) eta) :=
  (isStronglyProgressive_reverseNoiseValue hab eta).isProgressive

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D eta : ℝ} (hD : 0≤D)
variable (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
variable (heta : 0≤eta) (hab : a≤b) (x : H → EuclideanSpace ℝ ι)

/-- Finite-mass retained freshness for the entire actual earlier solution record. -/
theorem reverseHistoryRecord_freshness (hx : Measurable x) (μ : Measure H) [IsFiniteMeasure μ]
    (t : Icc a b) {A : Set (ReversePastRecord a t.val ι H)} (hA : MeasurableSet A)
    {C : Set (VectorPath t.val b ι)} (hC : MeasurableSet C) :
    (μ.prod (vectorPathLaw hab ι))
      (reverseHistoryRecord prior hD hm heta hab x t ⁻¹' A ∩ futureObservation t ⁻¹' C)=
      (μ.prod (vectorPathLaw hab ι)) (reverseHistoryRecord prior hD hm heta hab x t ⁻¹' A)*
        vectorPathLaw t.2.2 ι C :=
  brownianHistory_freshness hab μ t
    ((measurable_reverseHistoryRecord_at prior hD hm heta hab x hx t) hA) hC

/-- Probability-only independence of the whole future noise from the full earlier record. -/
theorem indepFun_reverseHistoryRecord_future (hx : Measurable x) (μ : Measure H) [IsProbabilityMeasure μ]
    (t : Icc a b) :
    IndepFun (reverseHistoryRecord prior hD hm heta hab x t) (futureObservation t)
      (μ.prod (vectorPathLaw hab ι)) :=
  indepFun_history_measurable_future hab μ t _
    (measurable_reverseHistoryRecord_at prior hD hm heta hab x hx t)

theorem indep_reverseHistoryRecord_future (hx : Measurable x) (μ : Measure H) [IsProbabilityMeasure μ]
    (t : Icc a b) :
    Indep (MeasurableSpace.comap (reverseHistoryRecord prior hD hm heta hab x t) inferInstance)
      (MeasurableSpace.comap (futureObservation t) inferInstance) (μ.prod (vectorPathLaw hab ι)) :=
  indepFun_reverseHistoryRecord_future prior hD hm heta hab x hx μ t

omit [MeasurableSpace H] in
/-- The pointwise equation keeps the initial forcing value for arbitrary continuous inputs. -/
theorem reverseHistoryValue_equation (ω : H × VectorPath a b ι) (t : Icc a b) :
    reverseHistoryValue prior hD hm heta hab x t ω=x ω.1+
      Real.sqrt (2*eta) • (ω.2 t-ω.2 ⟨a,le_rfl,hab⟩)+
      ∫ r in a..(t:ℝ),reverseDrift prior eta r
        (forcingExtension hab (reverseSolutionPath prior hD hm heta hab (x ω.1,ω.2)) r) :=
  reverseSolutionPath_equation prior hD hm heta hab (x ω.1,ω.2) t

omit [MeasurableSpace H] in
theorem reverseHistoryValue_integrable (ω : H × VectorPath a b ι) (s t : ℝ) :
    IntervalIntegrable (fun r => reverseDrift prior eta r
      (forcingExtension hab (reverseSolutionPath prior hD hm heta hab (x ω.1,ω.2)) r)) volume s t :=
  reverseSolutionPath_integrable prior hD hm heta hab (x ω.1,ω.2) s t

/-- A single lifted zero-initial Brownian event supports every time and every original label. -/
theorem reverseHistoryValue_ae_equation (μ : Measure H) [IsFiniteMeasure μ] :
    ∀ᵐ ω ∂μ.prod (vectorPathLaw hab ι), ∀ t : Icc a b,
      reverseHistoryValue prior hD hm heta hab x t ω=x ω.1+reverseNoiseValue eta t ω+
      ∫ r in a..(t:ℝ),reverseDrift prior eta r
        (forcingExtension hab (reverseSolutionPath prior hD hm heta hab (x ω.1,ω.2)) r) := by
  have hz : ∀ᵐ ω ∂μ.prod (vectorPathLaw hab ι), ω.2 ⟨a,le_rfl,hab⟩=0 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      ((ContinuousMap.measurable_eval _).comp measurable_snd) measurable_const)).2
    exact Filter.Eventually.of_forall (fun _ => vectorPathLaw_initial hab)
  filter_upwards [hz] with ω hω
  intro t
  simpa only [hω,sub_zero,reverseNoiseValue,brownianValue] using
    reverseHistoryValue_equation prior hD hm heta hab x ω t

end SqrtDiffusion.Diffusion
