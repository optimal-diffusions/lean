import SqrtDiffusion.Algorithm.Execution.CanonicalPicardPerturbation

/-! # Genuine prior second moments supply the derivative integrability premise

A bound on a totalized real integral alone is deliberately not used. No density,
centering or nonsingularity assumption occurs. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Execution
variable {ι : Type*} [Fintype ι]

/-- The source nonnegative second moment is a genuine integrability certificate. -/
theorem memLp_id_two_of_lintegral_norm_sq_ne_top
    (μ : Measure (EuclideanSpace ℝ ι))
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂μ) ≠ ∞) : MemLp id 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).2
  exact (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable
    (measurable_id.norm.pow_const 2).aestronglyMeasurable
    (ae_of_all μ (fun x => sq_nonneg ‖x‖))).1 hm

/-- Any finite real upper bound on the nonnegative integral supplies MemLp. -/
theorem memLp_id_two_of_lintegral_norm_sq_le
    (μ : Measure (EuclideanSpace ℝ ι)) (D : ℝ)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂μ) ≤ ENNReal.ofReal D) : MemLp id 2 μ :=
  memLp_id_two_of_lintegral_norm_sq_ne_top μ
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm)
end SqrtDiffusion.Algorithm.Execution
