import SqrtDiffusion.Tests.GaussianSquareMGF
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Sharp scalar centered-square Gaussian cumulant inequalities -/

noncomputable section
open Real Set MeasureTheory ProbabilityTheory

namespace SqrtDiffusion.Tests

private def squareCumulantGap (θ : ℝ) : ℝ :=
  θ ^ 2 / (1 - 2 * θ) + θ + Real.log (1 - 2 * θ) / 2

private theorem hasDerivAt_squareCumulantGap (θ : ℝ) (hθ : θ < 1 / 2) :
    HasDerivAt squareCumulantGap (2 * θ ^ 2 / (1 - 2 * θ) ^ 2) θ := by
  have hd : 1 - 2 * θ ≠ 0 := by linarith
  have hden : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) θ :=
    by simpa only [id_eq, mul_one] using ((hasDerivAt_id θ).const_mul 2).const_sub 1
  have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * θ) θ := by
    simpa using hasDerivAt_pow 2 θ
  have h := ((hpow.div hden hd).add (hasDerivAt_id θ)).add (hden.log hd |>.div_const 2)
  convert h using 1
  · rfl
  · field_simp [hd]
    ring

/-- Upper Gaussian centered-square cumulant with the exact variance and singularity constants. -/
theorem gaussianSquareCumulant_upper (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2) :
    -θ - Real.log (1 - 2 * θ) / 2 ≤ θ ^ 2 / (1 - 2 * θ) := by
  have hcont : ContinuousOn squareCumulantGap (Icc 0 θ) := by
    intro x hx
    exact (hasDerivAt_squareCumulantGap x (by linarith [hx.2])).continuousAt.continuousWithinAt
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) θ) hcont
    (fun x hx => (hasDerivAt_squareCumulantGap x (by
      have hx' := interior_subset hx
      linarith [hx'.2])).hasDerivWithinAt)
    (fun x _ => show 0 ≤ 2 * x ^ 2 / (1 - 2 * x) ^ 2 by positivity)
  have h := hmono (left_mem_Icc.mpr hθ0) (right_mem_Icc.mpr hθ0) hθ0
  norm_num [squareCumulantGap] at h
  linarith

/-- Lower-tail cumulant has no singularity and retains the sharp variance coefficient. -/
theorem gaussianSquareCumulant_lower (θ : ℝ) (hθ : 0 ≤ θ) :
    θ - Real.log (1 + 2 * θ) / 2 ≤ θ ^ 2 := by
  have hlog := Real.le_log_one_add_of_nonneg (show 0 ≤ 2 * θ by positivity)
  have he : 2 * (2 * θ) / (2 * θ + 2) = 2 * θ / (θ + 1) := by field_simp
  rw [he] at hlog
  have hrat : 2 * θ - 2 * θ ^ 2 ≤ 2 * θ / (θ + 1) := by
    apply (le_div_iff₀ (by positivity : 0 < θ + 1)).mpr
    nlinarith [mul_nonneg hθ (sq_nonneg θ)]
  linarith

/-- Actual scalar positive MGF bound, with the sharp centered-square constants. -/
theorem integral_exp_centered_gaussian_sq_upper (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2) :
    (∫ x : ℝ, Real.exp (θ * (x ^ 2 - 1)) ∂gaussianReal 0 1) ≤
      Real.exp (θ ^ 2 / (1 - 2 * θ)) := by
  have hd : 0 < 1 - 2 * θ := by linarith
  calc
    _ = Real.exp (-θ - Real.log (1 - 2 * θ) / 2) := by
      rw [integral_exp_centered_gaussian_sq θ hθ, Real.exp_sub,
        ← Real.log_sqrt hd.le, Real.exp_log (Real.sqrt_pos.mpr hd)]
    _ ≤ _ := Real.exp_le_exp.mpr (gaussianSquareCumulant_upper θ hθ0 hθ)

/-- Actual scalar negative MGF bound valid at arbitrary positive amplitude. -/
theorem integral_exp_neg_centered_gaussian_sq_upper (θ : ℝ) (hθ : 0 ≤ θ) :
    (∫ x : ℝ, Real.exp (-θ * (x ^ 2 - 1)) ∂gaussianReal 0 1) ≤ Real.exp (θ ^ 2) := by
  have hd : 0 < 1 + 2 * θ := by positivity
  have he : 1 - 2 * -θ = 1 + 2 * θ := by ring
  calc
    _ = Real.exp (θ - Real.log (1 + 2 * θ) / 2) := by
      rw [integral_exp_centered_gaussian_sq (-θ) (by linarith), neg_neg, he, Real.exp_sub,
        ← Real.log_sqrt hd.le, Real.exp_log (Real.sqrt_pos.mpr hd)]
    _ ≤ _ := Real.exp_le_exp.mpr (gaussianSquareCumulant_lower θ hθ)

end SqrtDiffusion.Tests
