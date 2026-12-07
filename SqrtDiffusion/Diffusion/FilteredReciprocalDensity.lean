import SqrtDiffusion.Diffusion.FilteredTerminalDriverChange

/-! The actual terminal density reverses the actual bounded endpoint tilt.
Every identity is derived from the constructed integral and its proved change
of driver; no reciprocal density or law identity is a hypothesis. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b K : ℝ} {hab : a≤b}
variable {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B : Ω → VectorPath a b ι}

/-- The actual stochastic exponential for the compensated driver at the
opposite parameter is the reciprocal original density, almost everywhere
under the actual tilted measure. No division by the tilt parameter is used. -/
theorem filteredEndpointExponential_compensated_reciprocal
    (hB : IsFilteredBrownianPath hab F Q B)
    (Theta : Icc a b → Ω → EuclideanSpace ℝ ι) (hTheta : IsProgressive F Theta)
    (hK : 0≤K) (hb : ∀ t omega,‖Theta t omega‖≤K) (lambda : ℝ) :
    filteredEndpointExponential (hB.compensated_under_endpointTilt Theta hTheta hK hb lambda)
      Theta hTheta hK hb (-lambda) =ᵐ[filteredEndpointTiltedMeasure hB Theta hTheta hK hb lambda]
      (fun omega => (filteredEndpointExponential hB Theta hTheta hK hb lambda omega)⁻¹) := by
  filter_upwards [filteredEndpointItoValue_compensated_under_endpointTilt hB Theta hTheta hK hb lambda]
    with omega homega
  change Real.exp ((-lambda)*filteredEndpointItoValue
      (hB.compensated_under_endpointTilt Theta hTheta hK hb lambda) Theta hTheta hK hb omega-
      (-lambda)^2/2*filteredFieldEnergy (a := a) (b := b) (ProgressiveAverage.intervalZero Theta) omega) =
    (Real.exp (lambda*filteredEndpointItoValue hB Theta hTheta hK hb omega-
      lambda^2/2*filteredFieldEnergy (a := a) (b := b) (ProgressiveAverage.intervalZero Theta) omega))⁻¹
  rw [homega,← Real.exp_neg]
  congr 1
  ring

/-- Reversing the actual endpoint tilt with its actual compensated Brownian
driver recovers the original measure. This includes arbitrary real tilts,
zero coefficient bounds and singleton horizons. -/
theorem filteredEndpointTiltedMeasure_compensated_reverse
    (hB : IsFilteredBrownianPath hab F Q B)
    (Theta : Icc a b → Ω → EuclideanSpace ℝ ι) (hTheta : IsProgressive F Theta)
    (hK : 0≤K) (hb : ∀ t omega,‖Theta t omega‖≤K) (lambda : ℝ) :
    filteredEndpointTiltedMeasure (hB.compensated_under_endpointTilt Theta hTheta hK hb lambda)
      Theta hTheta hK hb (-lambda) = Q := by
  have he := filteredEndpointExponential_compensated_reciprocal hB Theta hTheta hK hb lambda
  change (filteredEndpointTiltedMeasure hB Theta hTheta hK hb lambda).withDensity _ = Q
  calc
    _ = (filteredEndpointTiltedMeasure hB Theta hTheta hK hb lambda).withDensity
        (fun omega => (ENNReal.ofReal (filteredEndpointExponential hB Theta hTheta hK hb lambda omega))⁻¹) := by
      apply withDensity_congr_ae
      filter_upwards [he] with omega homega
      rw [homega,ENNReal.ofReal_inv_of_pos (filteredEndpointExponential_pos hB Theta hTheta hK hb lambda omega)]
    _ = Q := withDensity_inv_same
      (measurable_filteredEndpointExponential hB Theta hTheta hK hb lambda).ennreal_ofReal
      (Eventually.of_forall fun omega =>
        (ENNReal.ofReal_pos.mpr (filteredEndpointExponential_pos hB Theta hTheta hK hb lambda omega)).ne')
      (Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)

end SqrtDiffusion.Diffusion
