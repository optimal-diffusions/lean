import SqrtDiffusion.Diffusion.BrownianCompensatedTestTransfer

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

variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}
variable (hab : a ≤ b)
variable (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K)

/-- The literal drift primitive as a continuous path, for every input path. -/
def brownianDriftPath (ω : H × VectorPath a b ι) : VectorPath a b ι :=
  ⟨fun t => ∫ u in a..t.val, intervalZero Theta u ω,
    ((integrable_intervalZero Theta (measurable_process _ hab Theta hTheta) hK hbound ω).continuous_primitive a).comp
      continuous_subtype_val⟩

/-- The path constructor agrees pointwise with the closed-interval Bochner integrals
used by the actual drift/test convergence theorems. -/
theorem brownianDriftPath_apply (ω : H × VectorPath a b ι) (t : Icc a b) :
    brownianDriftPath hab Theta hTheta hK hbound ω t = ∫ u in Icc a t.val, intervalZero Theta u ω := by
  change (∫ u in a..t.val, intervalZero Theta u ω) = _
  rw [intervalIntegral.integral_of_le t.property.1, integral_Icc_eq_integral_Ioc]

/-- Each drift evaluation is measurable in the original raw past at that time. -/
theorem measurable_brownianDriftPath_at (t : Icc a b) :
    Measurable[brownianHistoryFiltration hab t]
      (fun ω => brownianDriftPath hab Theta hTheta hK hbound ω t) := by
  have hp := measurable_prefix (brownianHistoryFiltration hab) Theta hTheta t
  let : MeasurableSpace (H × VectorPath a b ι) := brownianHistoryFiltration hab t
  have hm : Measurable (fun ω : H × VectorPath a b ι =>
      ∫ u in Icc a t.val, intervalZero (pastCoefficient Theta t) u ω) :=
    (measurable_intervalZero (pastCoefficient Theta t) hp).stronglyMeasurable.integral_prod_left.measurable
  convert hm using 1
  funext ω
  rw [brownianDriftPath_apply]
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  exact (intervalZero_prefix Theta t hu.2 ω).symm

/-- The actual compensated continuous path on the existing carrier. -/
def brownianCompensatedPath (lambda : ℝ) (ω : H × VectorPath a b ι) : VectorPath a b ι :=
  ω.2 - lambda • brownianDriftPath hab Theta hTheta hK hbound ω

/-- Pointwise connection to the literal drift integrals, with the original minus sign. -/
theorem brownianCompensatedPath_apply (lambda : ℝ) (ω : H × VectorPath a b ι) (t : Icc a b) :
    brownianCompensatedPath hab Theta hTheta hK hbound lambda ω t =
      brownianValue t ω - lambda • (∫ u in Icc a t.val, intervalZero Theta u ω) := by
  change ω.2 t - lambda • brownianDriftPath hab Theta hTheta hK hbound ω t = _
  rw [brownianDriftPath_apply]
  rfl

/-- Adaptedness uses the unchanged original raw-history filtration. -/
theorem stronglyAdapted_brownianCompensatedPath (lambda : ℝ) :
    StronglyAdapted (brownianHistoryFiltration hab)
      (fun t ω => brownianCompensatedPath hab Theta hTheta hK hbound lambda ω t) := by
  intro t
  exact ((measurable_brownianValue_at hab (s:=t) (t:=t) le_rfl).sub
    ((measurable_brownianDriftPath_at hab Theta hTheta hK hbound t).const_smul lambda)).stronglyMeasurable

/-- The compensated output is genuinely measurable as a continuous-path-valued map. -/
theorem measurable_brownianCompensatedPath (lambda : ℝ) :
    Measurable (brownianCompensatedPath hab Theta hTheta hK hbound lambda) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (stronglyAdapted_brownianCompensatedPath hab Theta hTheta hK hbound lambda t).measurable.mono
    ((brownianHistoryFiltration hab).le t) le_rfl

/-- Initial evaluation is preserved on every input path, not only almost everywhere. -/
theorem brownianCompensatedPath_initial (lambda : ℝ) (ω : H × VectorPath a b ι) :
    brownianCompensatedPath hab Theta hTheta hK hbound lambda ω ⟨a, le_rfl, hab⟩ =
      ω.2 ⟨a, le_rfl, hab⟩ := by
  simp [brownianCompensatedPath, brownianDriftPath]

end SqrtDiffusion.Diffusion
