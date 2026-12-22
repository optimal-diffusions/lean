import DiffusionLower.Dense.Grid
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue

/-! The current oracle's radial cutoff has a tolerance-independent Lipschitz
constant. Global smoothness of the cutoff includes both transition endpoints.
-/

noncomputable section
open InnerProductSpace
open scoped RealInnerProductSpace

namespace DiffusionLower.CurrentManuscript

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem radial_cutoff_derivative (a : ℝ) (ha : 0 ≤ a) (x : E) {M : ℝ}
    (hM : 0 ≤ M) (hχ : ∀ z, |deriv Dense.cutoff z| ≤ M) :
    ∃ T : E →L[ℝ] E, HasFDerivAt (fun v : E => Dense.cutoff (a * ‖v‖ ^ 2) • v) T x ∧
      ‖T‖ ≤ 1 + 4 * M := by
  let z := a * ‖x‖ ^ 2
  let B : E →L[ℝ] ℝ := deriv Dense.cutoff z • (a • (2 • innerSL ℝ x))
  let T : E →L[ℝ] E := Dense.cutoff z • ContinuousLinearMap.id ℝ E + B.smulRight x
  have hnorm := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul a
  have hc := (Dense.contDiff_cutoff.differentiable (by simp) z).hasDerivAt
  have hcut : HasFDerivAt (fun v : E => Dense.cutoff (a * ‖v‖ ^ 2)) B x :=
    hc.comp_hasFDerivAt_of_eq x hnorm (show z = a * ‖x‖ ^ 2 from rfl)
  have hz : 0 ≤ z := mul_nonneg ha (sq_nonneg _)
  have hs : |deriv Dense.cutoff z| * z ≤ 2 * M := by
    by_cases hz2 : z ≤ 2
    · have h1 := mul_le_mul_of_nonneg_right (hχ z) hz
      have h2 := mul_le_mul_of_nonneg_left hz2 hM
      nlinarith
    · rw [Dense.deriv_cutoff_of_two_le (le_of_not_ge hz2), abs_zero, zero_mul]
      positivity
  refine ⟨T, hcut.smul (hasFDerivAt_id x), ?_⟩
  have hfirst : ‖Dense.cutoff z • ContinuousLinearMap.id ℝ E‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Dense.cutoff_nonneg z)]
    have hh := mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E))
      (Dense.cutoff_nonneg z)
    exact hh.trans (by simpa only [mul_one] using Dense.cutoff_le_one z)
  have hsecond : ‖B.smulRight x‖ ≤ 4 * M := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    simp only [B, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    rw [RCLike.norm_nsmul (K := ℝ), innerSL_apply_norm]
    norm_num [nsmul_eq_mul]
    change |deriv Dense.cutoff z| * (a * (2 * ‖x‖)) * ‖x‖ ≤ 4 * M
    have heq : |deriv Dense.cutoff z| * (a * (2 * ‖x‖)) * ‖x‖ =
        2 * (|deriv Dense.cutoff z| * z) := by dsimp only [z]; ring
    rw [heq]
    linarith
  exact (norm_add_le _ _).trans (add_le_add hfirst hsecond)

theorem radial_cutoff_lipschitz (a : ℝ) (ha : 0 ≤ a) {M : ℝ}
    (hM : 0 ≤ M) (hχ : ∀ z, |deriv Dense.cutoff z| ≤ M) (x y : E) :
    ‖Dense.cutoff (a * ‖x‖ ^ 2) • x - Dense.cutoff (a * ‖y‖ ^ 2) • y‖ ≤
      (1 + 4 * M) * ‖x - y‖ := by
  apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fun v : E => Dense.cutoff (a * ‖v‖ ^ 2) • v)
    (fun z _ => ?_) (fun z _ => ?_) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  · obtain ⟨T, hT, _⟩ := radial_cutoff_derivative a ha z hM hχ
    exact hT.differentiableAt
  · obtain ⟨T, hT, hbound⟩ := radial_cutoff_derivative a ha z hM hχ
    rwa [hT.fderiv]

end DiffusionLower.CurrentManuscript
