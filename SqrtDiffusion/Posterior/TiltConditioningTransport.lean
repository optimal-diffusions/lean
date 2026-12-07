import SqrtDiffusion.Posterior.TiltConditioningRecentering

/-! # Exact negative-quadratic likelihood transport after recentering -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- Recentering changes the anchor and contributes one common positive scalar factor. -/
theorem gaussianTiltWeight_add_signal (t : ℝ) (β g v m : EuclideanSpace ℝ ι) :
    Real.exp (t ^ 2 * ⟪β, v + m⟫) * gaussianExponential t g (v + m) =
      Real.exp (t * ⟪g, m⟫ - t ^ 2 * ‖m‖ ^ 2 / 2 + t ^ 2 * ⟪β, m⟫) *
        (Real.exp (t ^ 2 * ⟪β - m, v⟫) * gaussianExponential t g v) := by
  unfold gaussianExponential
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [norm_add_sq_real]
  simp only [inner_add_right, inner_sub_left, inner_add_left]
  rw [real_inner_comm v m, real_inner_comm m g]
  ring

omit [IsProbabilityMeasure μ] in
/-- The actual partition transforms by the same common scalar factor. -/
theorem gaussianTiltPartition_add_signal (t : ℝ) (β g m : EuclideanSpace ℝ ι)
    (V : Ω → EuclideanSpace ℝ ι) :
    gaussianTiltPartition μ (t ^ 2) t β (fun ω => V ω + m) g =
      Real.exp (t * ⟪g, m⟫ - t ^ 2 * ‖m‖ ^ 2 / 2 + t ^ 2 * ⟪β, m⟫) *
        gaussianTiltPartition μ (t ^ 2) t (β - m) V g := by
  unfold gaussianTiltPartition gaussianWeightedNumerator
  simp_rw [gaussianTiltWeight_add_signal]
  exact integral_const_mul _ _

/-- The normalized mean transforms exactly at unchanged Gaussian argument.
All involved scalar and vector integrals are genuinely finite. -/
theorem gaussianTiltMean_add_centered_signal (t : ℝ) (β g m : EuclideanSpace ℝ ι)
    (V : Ω → EuclideanSpace ℝ ι) (hV : Measurable V) (R : ℝ) (hR : 0 ≤ R)
    (hVbound : ∀ᵐ ω ∂μ, ‖V ω‖ ≤ R) (hcenter : ∫ ω, V ω ∂μ = 0) :
    gaussianTiltMean μ (t ^ 2) t β (fun ω => V ω + m) g =
      m + gaussianTiltMean μ (t ^ 2) t (β - m) V g := by
  let C := Real.exp (t * ⟪g, m⟫ - t ^ 2 * ‖m‖ ^ 2 / 2 + t ^ 2 * ⟪β, m⟫)
  let w := fun ω => Real.exp (t ^ 2 * ⟪β - m, V ω⟫)
  let W := Real.exp (|t ^ 2| * ‖β - m‖ * R)
  let Z := gaussianTiltPartition μ (t ^ 2) t (β - m) V g
  let N := ∫ ω, (w ω * gaussianExponential t g (V ω)) • V ω ∂μ
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hwbound := ae_abs_anchorWeight_le_exp (t ^ 2) (β - m) V R hVbound
  have hiZ := integrable_bounded_gaussianNumerator_section t g V w hV hw R W hR (Real.exp_nonneg _) hVbound hwbound
  have hiN := integrable_bounded_weighted_gaussianVector_section t g V w hV hw R W hR (Real.exp_nonneg _) hVbound hwbound
  have hZpos : 0 < Z := gaussianTiltPartition_pos (t ^ 2) t (β - m) V g hV R hR hVbound hcenter
  have hCpos : 0 < C := Real.exp_pos _
  have hpart : gaussianTiltPartition μ (t ^ 2) t β (fun ω => V ω + m) g = C * Z := by
    exact gaussianTiltPartition_add_signal t β g m V
  have hnum : (∫ ω, (Real.exp (t ^ 2 * ⟪β, V ω + m⟫) * gaussianExponential t g (V ω + m)) • (V ω + m) ∂μ) =
      C • (N + Z • m) := by
    simp_rw [gaussianTiltWeight_add_signal]
    change (∫ ω, (C * (w ω * gaussianExponential t g (V ω))) • (V ω + m) ∂μ) = C • (N + Z • m)
    have heq (ω : Ω) : (C * (w ω * gaussianExponential t g (V ω))) • (V ω + m) =
        C • ((w ω * gaussianExponential t g (V ω)) • V ω + (w ω * gaussianExponential t g (V ω)) • m) := by module
    simp_rw [heq]
    rw [integral_smul, integral_add hiN (hiZ.smul_const m), integral_smul_const]
    rfl
  unfold gaussianTiltMean
  rw [hpart, hnum]
  change (C * Z)⁻¹ • C • (N + Z • m) = m + Z⁻¹ • N
  have hcancel : (C * Z)⁻¹ * C = Z⁻¹ := by field_simp
  rw [smul_smul, hcancel, smul_add, smul_smul, inv_mul_cancel₀ hZpos.ne', one_smul]
  abel

/-- The actual restricted likelihood mean is the shifted centered likelihood mean;
the Gaussian argument is unchanged and the new anchor is exactly β−m_A. -/
theorem gaussianTiltMean_tiltConditioning_recenter (t : ℝ) (β g r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (R : ℝ) (hR : 0 ≤ R)
    (hA : μ (tiltConditioningSet r U R) ≠ 0) :
    gaussianTiltMean (tiltConditioningLaw μ r U R) (t ^ 2) t β U g =
      tiltConditioningMean μ r U R + gaussianTiltMean (tiltConditioningLaw μ r U R) (t ^ 2) t
        (β - tiltConditioningMean μ r U R) (tiltConditioningCenteredSignal μ r U R) g := by
  have : IsProbabilityMeasure (tiltConditioningLaw μ r U R) := isProbabilityMeasure_tiltConditioningLaw r U R hA
  have hV := measurable_tiltConditioningCenteredSignal (μ := μ) r U hU R
  have hb := (ae_tiltConditioningCenteredSignal_bounds (μ := μ) r U hU R).mono fun _ h => h.1
  have hc := integral_tiltConditioningCenteredSignal r U hU R hA
  have h := gaussianTiltMean_add_centered_signal (μ := tiltConditioningLaw μ r U R) t β g
    (tiltConditioningMean μ r U R) (tiltConditioningCenteredSignal μ r U R) hV
    (R + ‖tiltConditioningMean μ r U R‖) (by positivity) hb hc
  have heq : (fun ω => tiltConditioningCenteredSignal μ r U R ω + tiltConditioningMean μ r U R) = U := by
    funext ω
    unfold tiltConditioningCenteredSignal
    abel
  rwa [heq] at h

/-- The original uncentered restricted partition is strictly positive. -/
theorem gaussianTiltPartition_tiltConditioning_pos (t : ℝ) (β g r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (R : ℝ) (hR : 0 ≤ R)
    (hA : μ (tiltConditioningSet r U R) ≠ 0) :
    0 < gaussianTiltPartition (tiltConditioningLaw μ r U R) (t ^ 2) t β U g := by
  have : IsProbabilityMeasure (tiltConditioningLaw μ r U R) := isProbabilityMeasure_tiltConditioningLaw r U R hA
  let V := tiltConditioningCenteredSignal μ r U R
  let m := tiltConditioningMean μ r U R
  have hm : (fun ω => V ω + m) = U := by funext ω; dsimp [V, m, tiltConditioningCenteredSignal]; abel
  have hpart := gaussianTiltPartition_add_signal (μ := tiltConditioningLaw μ r U R) t β g m V
  rw [hm] at hpart
  rw [hpart]
  apply mul_pos (Real.exp_pos _)
  exact gaussianTiltPartition_pos (t ^ 2) t (β - m) V g
    (measurable_tiltConditioningCenteredSignal (μ := μ) r U hU R)
    (R + ‖m‖) (by positivity)
    ((ae_tiltConditioningCenteredSignal_bounds (μ := μ) r U hU R).mono fun _ h => h.1)
    (integral_tiltConditioningCenteredSignal r U hU R hA)

end SqrtDiffusion.Posterior
