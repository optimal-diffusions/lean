import SqrtDiffusion.Diffusion.BrownianCompensatedPath

/-! A progressive ordinary drift primitive needs integrability on each path,
not a uniform bound across paths. This adapts the existing bounded primitive
proof without changing its original-history measurability argument. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian ProgressiveAverage
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}
variable (hab : a ≤ b)
variable (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hi : ∀ omega, Integrable (fun u => intervalZero Theta u omega) volume)

/-- The literal integral primitive on each input path. Applications must prove
pathwise integrability; local boundedness of a Borel drift is one supplier. -/
def progressiveDriftPath (omega : H × VectorPath a b ι) : VectorPath a b ι :=
  ⟨fun t => ∫ u in a..t.val, intervalZero Theta u omega,
    ((hi omega).continuous_primitive a).comp continuous_subtype_val⟩

include hTheta

/-- Each evaluation is an actual prefix-measurable ordinary integral. -/
theorem measurable_progressiveDriftPath_at (t : Icc a b) :
    Measurable[brownianHistoryFiltration hab t]
      (fun omega => progressiveDriftPath Theta hi omega t) := by
  have hp := measurable_prefix (brownianHistoryFiltration hab) Theta hTheta t
  let : MeasurableSpace (H × VectorPath a b ι) := brownianHistoryFiltration hab t
  have hm : Measurable (fun omega : H × VectorPath a b ι =>
      ∫ u in Icc a t.val, intervalZero (pastCoefficient Theta t) u omega) :=
    (measurable_intervalZero (pastCoefficient Theta t) hp).stronglyMeasurable.integral_prod_left.measurable
  convert hm using 1
  funext omega
  change (∫ u in a..t.val, intervalZero Theta u omega) = _
  rw [intervalIntegral.integral_of_le t.property.1, ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  exact (intervalZero_prefix Theta t hu.2 omega).symm

/-- The actual primitive is adapted to the original history filtration. -/
theorem stronglyAdapted_progressiveDriftPath :
    StronglyAdapted (brownianHistoryFiltration hab)
      (fun t omega => progressiveDriftPath Theta hi omega t) :=
  fun t => (measurable_progressiveDriftPath_at hab Theta hTheta hi t).stronglyMeasurable

/-- Pathspace measurability follows from prefix-measurable evaluations. -/
theorem measurable_progressiveDriftPath : Measurable (progressiveDriftPath Theta hi) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (measurable_progressiveDriftPath_at hab Theta hTheta hi t).mono
    ((brownianHistoryFiltration hab).le t) le_rfl

end SqrtDiffusion.Diffusion
