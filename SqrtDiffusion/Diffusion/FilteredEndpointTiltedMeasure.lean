import SqrtDiffusion.Diffusion.FilteredEndpointExponential
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The actual bounded terminal tilt on the original arbitrary filtered space.
Probability, equivalence and preservation of the full original initial sigma
algebra follow from the actual exponential, without a future-law premise. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter ProgressiveAverage
open scoped Topology
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b K : ℝ} {hab : a ≤ b}
variable {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B : Ω → VectorPath a b ι}
variable (hB : IsFilteredBrownianPath hab F Q B)
variable (Theta : Icc a b → Ω → EuclideanSpace ℝ ι) (hTheta : IsProgressive F Theta)
variable (hK : 0 ≤ K) (hb : ∀ t omega,‖Theta t omega‖ ≤ K) (lambda : ℝ)

/-- The literal exponential density on the unchanged original space. -/
def filteredEndpointTiltedMeasure : Measure Ω :=
  Q.withDensity (fun omega => ENNReal.ofReal (filteredEndpointExponential hB Theta hTheta hK hb lambda omega))

theorem isProbabilityMeasure_filteredEndpointTiltedMeasure :
    IsProbabilityMeasure (filteredEndpointTiltedMeasure hB Theta hTheta hK hb lambda) := by
  have hn := filteredEndpointExponential_normalization hB Theta hTheta hK hb lambda
  constructor
  rw [filteredEndpointTiltedMeasure,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hn.1
      (Eventually.of_forall fun omega => (filteredEndpointExponential_pos hB Theta hTheta hK hb lambda omega).le),hn.2.1]
  exact ENNReal.ofReal_one

/-- Both absolute-continuity directions are derived from actual strict density
positivity; no paths or original past events are discarded. -/
theorem filteredEndpointTiltedMeasure_equivalent :
    (filteredEndpointTiltedMeasure hB Theta hTheta hK hb lambda ≪ Q) ∧
      (Q ≪ filteredEndpointTiltedMeasure hB Theta hTheta hK hb lambda) := by
  have hn := filteredEndpointExponential_normalization hB Theta hTheta hK hb lambda
  constructor
  · exact withDensity_absolutelyContinuous _ _
  · exact withDensity_absolutelyContinuous' hn.1.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun omega => (ENNReal.ofReal_pos.mpr
        (filteredEndpointExponential_pos hB Theta hTheta hK hb lambda omega)).ne')

/-- Every event of the full original initial filtration has the same measure. -/
theorem filteredEndpointTiltedMeasure_initial (A : Set Ω)
    (hA : MeasurableSet[F ⟨a,le_rfl,hab⟩] A) :
    filteredEndpointTiltedMeasure hB Theta hTheta hK hb lambda A = Q A := by
  let : IsProbabilityMeasure Q := hB.probability
  let Z := filteredEndpointExponential hB Theta hTheta hK hb lambda
  have hm := F.le ⟨a,le_rfl,hab⟩
  have hn := filteredEndpointExponential_normalization hB Theta hTheta hK hb lambda
  have hi : (∫ omega in A,Z omega ∂Q) = Q.real A := by
    rw [← setIntegral_condExp hm hn.1 hA]
    calc
      _ = ∫ _ in A,(1 : ℝ) ∂Q := setIntegral_congr_ae (hm A hA) (hn.2.2.mono fun _ h _ => h)
      _ = _ := by simp
  change Q.withDensity (fun omega => ENNReal.ofReal (Z omega)) A = Q A
  rw [withDensity_apply _ (hm A hA),
    ← ofReal_integral_eq_lintegral_ofReal hn.1.integrableOn
      (Eventually.of_forall fun omega => (filteredEndpointExponential_pos hB Theta hTheta hK hb lambda omega).le),hi]
  exact ENNReal.ofReal_toReal (measure_ne_top Q A)

end SqrtDiffusion.Diffusion
