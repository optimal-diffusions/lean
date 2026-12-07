import SqrtDiffusion.Diffusion.BrownianEndpointExponential
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Actual terminal tilted probability and preservation of initial history

The density is the already constructed bounded terminal exponential, on the
unchanged full labelled path carrier. Its proved normalization gives a genuine
probability; strict positivity gives equivalence of measures. Conditional
normalization preserves every event in the original initial raw sigma-algebra.
No Gaussian increment law, compensated process or localization is asserted.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter ProgressiveAverage
open scoped Topology
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}
variable (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
variable (Theta : Icc a b → (H × VectorPath a b ι) → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda : ℝ)

/-- The literal terminal exponential tilt on the original labelled carrier. -/
def brownianEndpointTiltedMeasure : Measure (H × VectorPath a b ι) :=
  (μ.prod (vectorPathLaw hab ι)).withDensity
    (fun ω => ENNReal.ofReal (brownianEndpointExponential hab μ Theta hTheta hK hbound lambda ω))

/-- Unit mass is derived from the actual bounded terminal exponential theorem. -/
theorem isProbabilityMeasure_brownianEndpointTiltedMeasure :
    IsProbabilityMeasure (brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda) := by
  have hn := brownianEndpointExponential_normalization hab μ Theta hTheta hK hbound lambda
  constructor
  rw [brownianEndpointTiltedMeasure, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal hn.1
      (Eventually.of_forall fun ω => (Real.exp_pos _).le), hn.2.1]
  exact ENNReal.ofReal_one

/-- Both directions of absolute continuity; no raw paths or labels are removed. -/
theorem brownianEndpointTiltedMeasure_equivalent :
    (brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda ≪
      μ.prod (vectorPathLaw hab ι)) ∧
    (μ.prod (vectorPathLaw hab ι) ≪
      brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda) := by
  have hn := brownianEndpointExponential_normalization hab μ Theta hTheta hK hbound lambda
  constructor
  · exact withDensity_absolutelyContinuous _ _
  · exact withDensity_absolutelyContinuous' hn.1.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun ω => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')

/-- Equality on the entire initial raw sigma-algebra, not just label events. -/
theorem brownianEndpointTiltedMeasure_initial (s : Set (H × VectorPath a b ι))
    (hs : MeasurableSet[brownianHistoryFiltration hab ⟨a, le_rfl, hab⟩] s) :
    brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda s =
      (μ.prod (vectorPathLaw hab ι)) s := by
  let P := μ.prod (vectorPathLaw hab ι)
  let Z := brownianEndpointExponential hab μ Theta hTheta hK hbound lambda
  let m : MeasurableSpace (H × VectorPath a b ι) := brownianHistoryFiltration hab ⟨a, le_rfl, hab⟩
  have hm : m ≤ MeasurableSpace.prod (inferInstance : MeasurableSpace H)
      (inferInstance : MeasurableSpace (VectorPath a b ι)) := (brownianHistoryFiltration hab).le _
  have hn := brownianEndpointExponential_normalization hab μ Theta hTheta hK hbound lambda
  have hi : ∫ ω in s, Z ω ∂P = P.real s := by
    rw [← setIntegral_condExp hm hn.1 hs]
    calc
      _ = ∫ _ in s, (1 : ℝ) ∂P :=
        setIntegral_congr_ae (hm s hs) (hn.2.2.mono fun _ h _ => h)
      _ = _ := by simp
  change P.withDensity (fun ω => ENNReal.ofReal (Z ω)) s = P s
  rw [withDensity_apply _ (hm s hs),
    ← ofReal_integral_eq_lintegral_ofReal hn.1.integrableOn
      (Eventually.of_forall fun ω => (Real.exp_pos _).le), hi]
  exact ENNReal.ofReal_toReal (measure_ne_top P s)

end SqrtDiffusion.Diffusion
