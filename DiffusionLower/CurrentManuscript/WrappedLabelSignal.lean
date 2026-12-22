import DiffusionLower.CurrentManuscript.WrappedSharpSignal
import DiffusionLower.CurrentManuscript.WrappedSmoothingGeometry

/-! Uniform label-event errors calibrated for near-half recognition. -/
noncomputable section
open Real
namespace DiffusionLower.CurrentManuscript
theorem current_wrapped_label_failure_bounds {γ s r ell : ℝ}
    (hγ : 0<γ) (_hs : 0<s) (hr : 0≤r) (_hell : 0≤ell)
    (hSep : ell≤exp (γ*r)) (hγsep : 2*γ≤1/384) (hγgate : 2*γ≤s^2/8)
    (hu : 2≤s*sqrt r) (hLarge : 2000≤exp (γ*r)) :
    ell*exp (-r/384)≤1/2000 ∧
      ell*exp (-(s*sqrt r-1)^2/2)≤1/2000 := by
  have hOne : exp (-(γ*r))≤1/2000 := by
    rw [exp_neg]
    exact (inv_le_comm₀ (exp_pos _) (by norm_num : (0:ℝ)<1/2000)).2 (by norm_num at *; exact hLarge)
  have hsS : (s*sqrt r)^2=s^2*r := by rw [mul_pow,sq_sqrt hr]
  have hG : s^2*r/8≤(s*sqrt r-1)^2/2 := by
    have h := mul_nonneg (by linarith : 0≤s*sqrt r-2)
      (by linarith : 0≤3*(s*sqrt r)-2)
    nlinarith only [h,hsS]
  constructor
  · calc
      _ ≤ exp (γ*r)*exp (-r/384) := mul_le_mul_of_nonneg_right hSep (exp_nonneg _)
      _ ≤ exp (-(γ*r)) := by
        rw [←exp_add]
        apply exp_le_exp.2
        nlinarith [mul_le_mul_of_nonneg_right hγsep hr]
      _ ≤ _ := hOne
  · calc
      _ ≤ exp (γ*r)*exp (-(s*sqrt r-1)^2/2) :=
        mul_le_mul_of_nonneg_right hSep (exp_nonneg _)
      _ ≤ exp (-(γ*r)) := by
        rw [←exp_add]
        apply exp_le_exp.2
        nlinarith [mul_le_mul_of_nonneg_right hγgate hr]
      _ ≤ _ := hOne

end DiffusionLower.CurrentManuscript
