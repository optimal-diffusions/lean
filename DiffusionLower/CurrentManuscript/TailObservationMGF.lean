import DiffusionLower.CurrentManuscript.TailObservation

/-! Genuine exponential moments of a scalar signal plus independent Gaussian noise. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DiffusionLower.CurrentManuscript

theorem scalarObservation_exp_integrable (μ : Measure ℝ) {δ θ : ℝ}
    (hθ : Integrable (fun y => Real.exp (θ*y)) μ) :
    Integrable (fun x => Real.exp (θ*x)) (scalarObservation μ δ) := by
  unfold scalarObservation
  apply (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
  have he : (fun p : ℝ × ℝ => Real.exp (θ*(p.1+Real.sqrt δ*p.2)))=
      fun p => Real.exp (θ*p.1)*Real.exp ((θ*Real.sqrt δ)*p.2) := by
    funext p
    rw [← Real.exp_add]
    congr 1
    ring
  change Integrable (fun p : ℝ × ℝ => Real.exp (θ*(p.1+Real.sqrt δ*p.2))) _
  rw [he]
  exact hθ.mul_prod (integrable_exp_mul_gaussianReal _)

theorem scalarObservation_mgf (μ : Measure ℝ) [IsFiniteMeasure μ] {δ : ℝ} (hδ : 0 ≤ δ) (θ : ℝ) :
    mgf (fun x => x) (scalarObservation μ δ) θ=mgf (fun x => x) μ θ*Real.exp (δ*θ^2/2) := by
  unfold mgf scalarObservation
  rw [integral_map (by fun_prop) (by fun_prop)]
  have he : (fun p : ℝ × ℝ => Real.exp (θ*(p.1+Real.sqrt δ*p.2)))=
      fun p => Real.exp (θ*p.1)*Real.exp ((θ*Real.sqrt δ)*p.2) := by
    funext p
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he,integral_prod_mul (fun y : ℝ => Real.exp (θ*y))
    (fun z : ℝ => Real.exp ((θ*Real.sqrt δ)*z))]
  change _*(mgf (fun x => x) (gaussianReal 0 1) (θ*Real.sqrt δ))=_
  rw [mgf_fun_id_gaussianReal]
  congr 1
  simp only [zero_mul,NNReal.coe_one,one_mul,zero_add,mul_pow,Real.sq_sqrt hδ]
  ring

end DiffusionLower.CurrentManuscript
