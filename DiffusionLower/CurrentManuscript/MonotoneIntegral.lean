import Mathlib.Probability.Moments.Covariance
import Mathlib.MeasureTheory.Integral.Prod

/-! The positive covariance of two monotone observables, with actual integrability. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace DiffusionLower.CurrentManuscript

theorem integral_mul_ge_of_monotoneOn (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {S : Set ℝ} {f g : ℝ → ℝ} (hS : ∀ᵐ y ∂μ, y ∈ S)
    (hf : MonotoneOn f S) (hg : MonotoneOn g S)
    (hfi : Integrable f μ) (hgi : Integrable g μ) (hfgi : Integrable (fun y => f y*g y) μ) :
    (∫ y, f y ∂μ)*(∫ y, g y ∂μ) ≤ ∫ y, f y*g y ∂μ := by
  let F := ∫ y, f y ∂μ
  let G := ∫ y, g y ∂μ
  let H := ∫ y, f y*g y ∂μ
  have hexpand (y : ℝ) :
      (∫ z, (f y-f z)*(g y-g z) ∂μ) = f y*g y-f y*G-g y*F+H := by
    have he : (fun z => (f y-f z)*(g y-g z)) =
        (fun z => (f y*g y-f y*g z-g y*f z)+f z*g z) := by funext z; ring
    have hc : Integrable (fun _ : ℝ => f y*g y) μ := integrable_const _
    have hi : Integrable (fun z => f y*g y-f y*g z) μ := hc.sub (hgi.const_mul (f y))
    have hj : Integrable (fun z => f y*g y-f y*g z-g y*f z) μ := hi.sub (hfi.const_mul (g y))
    rw [he, integral_add hj hfgi, integral_sub hi (hfi.const_mul (g y)),
      integral_sub hc (hgi.const_mul (f y)), integral_const_mul, integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
    rfl
  have hnn : ∀ᵐ y ∂μ, 0 ≤ f y*g y-f y*G-g y*F+H := by
    filter_upwards [hS] with y hy
    rw [← hexpand]
    apply integral_nonneg_of_ae
    filter_upwards [hS] with z hz
    rcases le_total y z with hyz | hzy
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf hy hz hyz))
        (sub_nonpos.mpr (hg hy hz hyz))
    · exact mul_nonneg (sub_nonneg.mpr (hf hz hy hzy)) (sub_nonneg.mpr (hg hz hy hzy))
  have h := integral_nonneg_of_ae hnn
  have hi : Integrable (fun y => f y*g y-f y*G-g y*F) μ :=
    (hfgi.sub (hfi.mul_const G)).sub (hgi.mul_const F)
  have hj : Integrable (fun y => f y*g y-f y*G) μ := hfgi.sub (hfi.mul_const G)
  rw [integral_add hi (integrable_const H),
    integral_sub hj (hgi.mul_const F),
    integral_sub hfgi (hfi.mul_const G)] at h
  simp only [integral_mul_const, integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  change 0 ≤ H-F*G-G*F+H at h
  change F*G ≤ H
  linarith

end DiffusionLower.CurrentManuscript
