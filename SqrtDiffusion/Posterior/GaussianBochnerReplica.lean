import SqrtDiffusion.Posterior.GaussianKernel

/-! # Exact Bochner inner-product replicas -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SqrtDiffusion.Posterior

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]

/-- Bochner norm-square reconstruction through the exact inner-product integral. -/
theorem norm_integral_sq_eq_integral_prod_inner (f : Ω → E) (hfmeas : Measurable f)
    (hf : Integrable f μ) :
    ‖∫ ω, f ω ∂μ‖ ^ 2 = ∫ ω, ⟪f ω.1, f ω.2⟫ ∂μ.prod μ := by
  have hi := hf.norm.mul_prod hf.norm
  have hip : Integrable (fun ω : Ω × Ω => ⟪f ω.1, f ω.2⟫) (μ.prod μ) := by
    refine hi.mono' (by fun_prop) ?_
    exact Filter.Eventually.of_forall fun ω => abs_real_inner_le_norm _ _
  rw [integral_prod _ hip]
  have heq (ω : Ω) : (∫ ω', ⟪f ω, f ω'⟫ ∂μ) = ⟪∫ ω', f ω' ∂μ, f ω⟫ := by
    rw [integral_inner hf]
    exact real_inner_comm _ _
  simp_rw [heq]
  rw [integral_inner hf, real_inner_self_eq_norm_sq]

end SqrtDiffusion.Posterior
