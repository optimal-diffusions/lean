import DiffusionLower.Revision20261203.CompactGaussianMass
import Mathlib.Probability.Moments.Basic

/-!
# Gaussian half-space receiver for the compact log-uniform construction

Both the background and each tail location are tested with the same terminal
event. The bounds are for actual Gaussian probability measures.
-/

open MeasureTheory ProbabilityTheory Set

namespace DiffusionLower.Revision20261203

theorem compact_gaussian_unit_right_tail {mean x : ℝ} (hx : 0 ≤ x) :
    (gaussianReal mean 1).real (Ici (mean + x)) ≤ Real.exp (-(x ^ 2) / 2) := by
  have h := measure_ge_le_exp_mul_mgf (X := fun z : ℝ => z)
    (μ := gaussianReal mean 1) (mean + x) hx (integrable_exp_mul_gaussianReal x)
  change (gaussianReal mean 1).real (Ici (mean + x)) ≤ _ at h
  rw [mgf_fun_id_gaussianReal, ← Real.exp_add] at h
  convert h using 1
  congr 1
  norm_num
  ring

theorem compact_gaussian_unit_left_tail {mean x : ℝ} (hx : 0 ≤ x) :
    (gaussianReal mean 1).real (Iic (mean - x)) ≤ Real.exp (-(x ^ 2) / 2) := by
  have h := measure_le_le_exp_mul_mgf (X := fun z : ℝ => z)
    (μ := gaussianReal mean 1) (mean - x) (neg_nonpos.mpr hx)
    (integrable_exp_mul_gaussianReal (-x))
  change (gaussianReal mean 1).real (Iic (mean - x)) ≤ _ at h
  rw [mgf_fun_id_gaussianReal, ← Real.exp_add] at h
  convert h using 1
  congr 1
  norm_num
  ring

/-- Exact tail-bound calibration used for the compact branch. -/
theorem compact_gaussian_beta_radius {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) :
    Real.exp (-((4 * Real.sqrt (Real.log (1 / β)) / 2) ^ 2) / 2) = β ^ 2 := by
  have hlog : 0 ≤ Real.log (1 / β) :=
    Real.log_nonneg ((le_div_iff₀ hβ).2 (by simpa using hβ1))
  have H : -((4 * Real.sqrt (Real.log (1 / β)) / 2) ^ 2) / 2 =
      Real.log β + Real.log β := by
    have h := Real.sq_sqrt hlog
    rw [one_div, Real.log_inv] at h
    rw [one_div, Real.log_inv]
    nlinarith
  rw [H, Real.exp_add, Real.exp_log hβ, pow_two]

/-- The background gives at most β² mass to the terminal event; every
tail location at least the prescribed radius gives at least 1-β². -/
theorem compact_gaussian_terminal_events {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) :
    let r := 4 * Real.sqrt (Real.log (1 / β))
    (gaussianReal 0 1).real (Ici (r/2)) ≤ β ^ 2 ∧
      ∀ u : ℝ, r ≤ u → 1 - β ^ 2 ≤ (gaussianReal u 1).real (Ici (r/2)) := by
  let r := 4 * Real.sqrt (Real.log (1 / β))
  have hr : 0 ≤ r / 2 := by unfold r; positivity
  have hE : Real.exp (-((r/2)^2)/2) = β ^ 2 := compact_gaussian_beta_radius hβ hβ1
  refine ⟨?_, ?_⟩
  · have h := compact_gaussian_unit_right_tail (mean := 0) hr
    simpa only [zero_add, hE] using h
  · intro u hu
    have h := compact_gaussian_unit_left_tail (mean := u) hr
    rw [hE] at h
    have hsub : (Ici (r/2))ᶜ ⊆ Iic (u-r/2) := by
      intro x hx
      rw [compl_Ici] at hx
      exact show x ≤ u-r/2 by linarith [mem_Iio.mp hx]
    have hT : (gaussianReal u 1).real ((Ici (r/2))ᶜ) ≤ β ^ 2 :=
      (measureReal_mono hsub).trans h
    rw [measureReal_compl measurableSet_Ici, probReal_univ] at hT
    linarith

end DiffusionLower.Revision20261203
