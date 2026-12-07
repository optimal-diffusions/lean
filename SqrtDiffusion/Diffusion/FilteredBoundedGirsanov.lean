import SqrtDiffusion.Diffusion.FilteredCompensatedFutureLaw

/-! Bounded progressive change of measure on an arbitrary filtered Brownian
space. The original filtration and its entire past are retained. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b K : ℝ} {hab : a ≤ b}
variable {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B : Ω → VectorPath a b ι}

/-- The actual compensated driver is Brownian under the actual terminal tilt,
relative to the unchanged original filtration. No strong representation,
approximation sequence, future-law, or stopped-law agreement is a premise. -/
theorem IsFilteredBrownianPath.compensated_under_endpointTilt
    (hB : IsFilteredBrownianPath hab F Q B)
    (Theta : Icc a b → Ω → EuclideanSpace ℝ ι) (hTheta : IsProgressive F Theta)
    (hK : 0 ≤ K) (hb : ∀ t omega,‖Theta t omega‖ ≤ K) (lambda : ℝ) :
    IsFilteredBrownianPath hab F (filteredEndpointTiltedMeasure hB Theta hTheta hK hb lambda)
      (filteredCompensatedPath (hab := hab) (B := B) Theta hTheta hK hb lambda) := by
  refine ⟨isProbabilityMeasure_filteredEndpointTiltedMeasure hB Theta hTheta hK hb lambda,
    measurable_filteredCompensatedPath hB Theta hTheta hK hb lambda,
    stronglyAdapted_filteredCompensatedPath hB Theta hTheta hK hb lambda, ?_, ?_⟩
  · have hQP := (filteredEndpointTiltedMeasure_equivalent hB Theta hTheta hK hb lambda).1
    filter_upwards [hQP.ae_le hB.initial] with omega homega
    rw [filteredCompensatedPath_initial]
    exact homega
  · intro s A hA
    exact filteredCompensatedPath_restricted_future_law hB Theta hTheta hK hb lambda s A hA

end SqrtDiffusion.Diffusion
