import SqrtDiffusion.Diffusion.BrownianCompensatedFutureLaw

/-! A Brownian continuous-path driver relative to a specified filtration.
The future law is required independently of every event in that filtration's
past. The canonical bounded Girsanov construction supplies all fields. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set
open Brownian

/-- A genuine filtration-aware Brownian driver on a finite time interval.
Continuity is part of the path carrier. No stopped solution-law agreement or
uniqueness assertion is included in this standard driver predicate. -/
structure IsFilteredBrownianPath {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {a b : ℝ} (hab : a ≤ b) (F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω))
    (Q : Measure Ω) (B : Ω → VectorPath a b ι) : Prop where
  probability : IsProbabilityMeasure Q
  measurable : Measurable B
  adapted : StronglyAdapted F (fun t omega => B omega t)
  initial : ∀ᵐ omega ∂Q, B omega ⟨a,le_rfl,hab⟩ = 0
  future : ∀ (s : Icc a b) (A : Set Ω), MeasurableSet[F s] A →
    (Q.restrict A).map (fun omega => vectorFuture s.property.1 s.property.2 (B omega)) =
      Q A • vectorPathLaw s.property.2 ι

variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}

/-- The actual compensated path under the actual bounded progressive terminal
tilt is Brownian relative to the unchanged original raw-history filtration. -/
theorem isFilteredBrownianPath_compensated
    (hab : a ≤ b) (mu : Measure H) [IsProbabilityMeasure mu]
    (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
    (hK : 0 ≤ K) (hbound : ∀ t omega, ‖Theta t omega‖ ≤ K) (lambda : ℝ) :
    IsFilteredBrownianPath hab (brownianHistoryFiltration hab)
      (brownianEndpointTiltedMeasure hab mu Theta hTheta hK hbound lambda)
      (brownianCompensatedPath hab Theta hTheta hK hbound lambda) := by
  refine ⟨isProbabilityMeasure_brownianEndpointTiltedMeasure hab mu Theta hTheta hK hbound lambda,
    measurable_brownianCompensatedPath hab Theta hTheta hK hbound lambda,
    stronglyAdapted_brownianCompensatedPath hab Theta hTheta hK hbound lambda, ?_, ?_⟩
  · have hzero : ∀ᵐ omega ∂mu.prod (vectorPathLaw hab ι), omega.2 ⟨a,le_rfl,hab⟩ = 0 :=
      Measure.quasiMeasurePreserving_snd.ae (vectorPathLaw_initial (ι := ι) hab)
    have hQP := (brownianEndpointTiltedMeasure_equivalent hab mu Theta hTheta hK hbound lambda).1
    filter_upwards [hQP.ae_le hzero] with omega homega
    rw [brownianCompensatedPath_initial]
    exact homega
  · intro s A hA
    exact brownianCompensatedPath_restricted_future_law hab mu Theta hTheta hK hbound lambda s A hA

end SqrtDiffusion.Diffusion
