import SqrtDiffusion.Diffusion.FilteredDriftConvergence

/-! # Actual compensated continuous path and original raw adaptation

A pointwise bounded progressive coefficient has an integrable real-time zero
extension on every input path. Its literal primitive therefore defines a
continuous VectorPath without an exceptional-set modification. Subtracting
this drift from the original path yields a measurable path-valued map whose
evaluations are adapted to the original raw history. No stochastic-integral
process, Gaussian law, or change-of-measure identification is claimed.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian ProgressiveAverage

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b K : ℝ} {hab : a ≤ b}
variable {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B : Ω → VectorPath a b ι}
variable (hB : IsFilteredBrownianPath hab F Q B)
variable (Theta : Icc a b → Ω → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (F) Theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K)

/-- The literal drift primitive as a continuous path, for every input path. -/
def filteredDriftPath (ω : Ω) : VectorPath a b ι :=
  ⟨fun t => ∫ u in a..t.val, intervalZero Theta u ω,
    ((integrable_intervalZero Theta (measurable_process F hab Theta hTheta) hK hbound ω).continuous_primitive a).comp
      continuous_subtype_val⟩

/-- The path constructor agrees pointwise with the closed-interval Bochner integrals
used by the actual drift/test convergence theorems. -/
theorem filteredDriftPath_apply (ω : Ω) (t : Icc a b) :
    filteredDriftPath (hab := hab) Theta hTheta hK hbound ω t = ∫ u in Icc a t.val, intervalZero Theta u ω := by
  change (∫ u in a..t.val, intervalZero Theta u ω) = _
  rw [intervalIntegral.integral_of_le t.property.1, integral_Icc_eq_integral_Ioc]

/-- Each drift evaluation is measurable in the original raw past at that time. -/
theorem measurable_filteredDriftPath_at (t : Icc a b) :
    Measurable[F t]
      (fun ω => filteredDriftPath (hab := hab) Theta hTheta hK hbound ω t) := by
  have hp := measurable_prefix (F) Theta hTheta t
  have hm : Measurable[F t] (fun ω : Ω =>
      ∫ u in Icc a t.val, intervalZero (pastCoefficient Theta t) u ω) := by
    let : MeasurableSpace Ω := F t
    exact (measurable_intervalZero (pastCoefficient Theta t) hp).stronglyMeasurable.integral_prod_left.measurable
  convert hm using 1
  funext ω
  rw [filteredDriftPath_apply]
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  exact (intervalZero_prefix Theta t hu.2 ω).symm

/-- The actual compensated continuous path on the existing carrier. -/
def filteredCompensatedPath (lambda : ℝ) (ω : Ω) : VectorPath a b ι :=
  B ω - lambda • filteredDriftPath (hab := hab) Theta hTheta hK hbound ω

/-- Pointwise connection to the literal drift integrals, with the original minus sign. -/
theorem filteredCompensatedPath_apply (lambda : ℝ) (ω : Ω) (t : Icc a b) :
    filteredCompensatedPath (hab := hab) (B := B) Theta hTheta hK hbound lambda ω t =
      B ω t - lambda • (∫ u in Icc a t.val, intervalZero Theta u ω) := by
  change B ω t - lambda • filteredDriftPath (hab := hab) Theta hTheta hK hbound ω t = _
  rw [filteredDriftPath_apply]

include hB in
/-- Adaptedness uses the unchanged original raw-history filtration. -/
theorem stronglyAdapted_filteredCompensatedPath (lambda : ℝ) :
    StronglyAdapted (F)
      (fun t ω => filteredCompensatedPath (hab := hab) (B := B) Theta hTheta hK hbound lambda ω t) := by
  intro t
  exact ((hB.adapted t).measurable.sub
    ((measurable_filteredDriftPath_at (hab := hab) Theta hTheta hK hbound t).const_smul lambda)).stronglyMeasurable

include hB in
/-- The compensated output is genuinely measurable as a continuous-path-valued map. -/
theorem measurable_filteredCompensatedPath (lambda : ℝ) :
    Measurable (filteredCompensatedPath (hab := hab) (B := B) Theta hTheta hK hbound lambda) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (stronglyAdapted_filteredCompensatedPath hB Theta hTheta hK hbound lambda t).measurable.mono
    (F.le t) le_rfl

/-- Initial evaluation is preserved on every input path, not only almost everywhere. -/
theorem filteredCompensatedPath_initial (lambda : ℝ) (ω : Ω) :
    filteredCompensatedPath (hab := hab) (B := B) Theta hTheta hK hbound lambda ω ⟨a, le_rfl, hab⟩ =
      B ω ⟨a, le_rfl, hab⟩ := by
  simp [filteredCompensatedPath, filteredDriftPath]

end SqrtDiffusion.Diffusion
