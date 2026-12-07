import SqrtDiffusion.Posterior.TiltConditioningRatio
import SqrtDiffusion.Posterior.TiltConditioningTailObservables

/-! # Actual restricted likelihood means remain in their support bounds -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Positive likelihood averaging preserves both support bounds pointwise in G. -/
theorem gaussianTiltMean_tiltConditioning_support (t : ℝ) (β g r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (R : ℝ) (hR : 0 ≤ R)
    (hA : μ (tiltConditioningSet r U R) ≠ 0) :
    ‖gaussianTiltMean (tiltConditioningLaw μ r U R) (t ^ 2) t β U g‖ ≤ R ∧
      |⟪r, gaussianTiltMean (tiltConditioningLaw μ r U R) (t ^ 2) t β U g⟫| ≤ R ^ 2 := by
  let ν := tiltConditioningLaw μ r U R
  let W := fun ω => tiltConditioningLikelihoodWeight t β g (U ω)
  let Z := gaussianTiltPartition ν (t ^ 2) t β U g
  have : IsProbabilityMeasure ν := isProbabilityMeasure_tiltConditioningLaw r U R hA
  have hb := ae_tiltConditioningLaw_bounds (μ := μ) r U hU R
  have hUnorm := hb.mono fun _ h => h.1
  have hanchor := ae_abs_anchorWeight_le_exp (t ^ 2) β U R hUnorm
  have hiW : Integrable W ν := integrable_bounded_gaussianNumerator_section t g U
    (fun ω => Real.exp (t ^ 2 * ⟪β, U ω⟫)) hU (by fun_prop) R
    (Real.exp (|t ^ 2| * ‖β‖ * R)) hR (Real.exp_nonneg _) hUnorm hanchor
  have hiN : Integrable (fun ω => W ω • U ω) ν := integrable_bounded_weighted_gaussianVector_section t g U
    (fun ω => Real.exp (t ^ 2 * ⟪β, U ω⟫)) hU (by fun_prop) R
    (Real.exp (|t ^ 2| * ‖β‖ * R)) hR (Real.exp_nonneg _) hUnorm hanchor
  have hW (ω : Ω) : 0 ≤ W ω := by dsimp [W]; unfold tiltConditioningLikelihoodWeight gaussianExponential; positivity
  have hZ : 0 < Z := gaussianTiltPartition_tiltConditioning_pos t β g r U hU R hR hA
  have hnorm : ‖∫ ω, W ω • U ω ∂ν‖ ≤ R * Z := by
    apply (norm_integral_le_of_norm_le (hiW.const_mul R) ?_).trans_eq
    · exact integral_const_mul R W
    · filter_upwards [hUnorm] with ω hω
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hW ω)]
      nlinarith [mul_le_mul_of_nonneg_left hω (hW ω)]
  have hproj : |⟪r, ∫ ω, W ω • U ω ∂ν⟫| ≤ R ^ 2 * Z := by
    rw [← integral_inner hiN r]
    change ‖∫ ω, ⟪r, W ω • U ω⟫ ∂ν‖ ≤ R ^ 2 * Z
    apply (norm_integral_le_of_norm_le (hiW.const_mul (R ^ 2)) ?_).trans_eq
    · exact integral_const_mul (R ^ 2) W
    · filter_upwards [hb] with ω hω
      rw [inner_smul_right, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW ω)]
      nlinarith [mul_le_mul_of_nonneg_left hω.2 (hW ω)]
  change ‖Z⁻¹ • (∫ ω, W ω • U ω ∂ν)‖ ≤ R ∧ |⟪r, Z⁻¹ • (∫ ω, W ω • U ω ∂ν)⟫| ≤ R ^ 2
  constructor
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hZ)]
    have h := mul_le_mul_of_nonneg_left hnorm (inv_pos.mpr hZ).le
    apply h.trans_eq
    field_simp
  · rw [inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hZ)]
    have h := mul_le_mul_of_nonneg_left hproj (inv_pos.mpr hZ).le
    apply h.trans_eq
    field_simp

/-- Jensen supplies an actual uniform inverse-denominator bound. -/
theorem gaussianTiltPartition_unbounded_anchor_inv_le (t : ℝ) (β g : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (hiU : Integrable U μ)
    (hi2 : Integrable (fun ω => ‖U ω‖ ^ 2) μ) (hcenter : ∫ ω, U ω ∂μ = 0) :
    0 ≤ (gaussianTiltPartition μ (t ^ 2) t β U g)⁻¹ ∧
    (gaussianTiltPartition μ (t ^ 2) t β U g)⁻¹ ≤ Real.exp (t ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂μ) / 2) := by
  have hl := gaussianTiltPartition_unbounded_anchor_lower t β g U hU hiU hi2 hcenter
  have hz := (Real.exp_pos _).trans_le hl
  refine ⟨(inv_pos.mpr hz).le, ?_⟩
  have h := (inv_le_inv₀ hz (Real.exp_pos _)).2 hl
  rw [← Real.exp_neg] at h
  convert h using 1
  congr 1
  ring

end SqrtDiffusion.Posterior
