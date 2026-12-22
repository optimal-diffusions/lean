import DiffusionLower.CurrentManuscript.TailRatio

/-! Posterior mean ordering for the genuine exponential core and reciprocal tail. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

namespace DiffusionLower.CurrentManuscript

theorem tailCorePosterior_integral {a R ell t x : ℝ}
    (ha : 0 < a) (haR : a < R) (hell : 0 < ell) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ u, g u ∂currentTailPosterior a R ell 0 1 t x) =
      (∫ u in a..R, tailGaussianLikelihood t x u*tailCoreDensity a R ell u*g u) /
        (∫ u in a..R, tailGaussianLikelihood t x u*tailCoreDensity a R ell u) := by
  simpa only [tailScalarDensity,mul_zero,sub_zero,one_mul,zero_div,zero_add,add_zero] using
    currentTailPosterior_integral (t := t) (x := x) ha haR hell
      (by norm_num : (0:ℝ) ≤ 0) (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1:ℝ) ≤ 1)
      (by norm_num : (1:ℝ) ≤ 2) hg

theorem tailCoreGaussianMass_pos {a R ell t x : ℝ}
    (ha : 0 < a) (haR : a < R) (hell : 0 < ell) :
    0 < ∫ u in a..R, tailGaussianLikelihood t x u*tailCoreDensity a R ell u := by
  simpa only [tailScalarDensity,mul_zero,sub_zero,one_mul,zero_div,zero_add,add_zero] using
    currentTailPosterior_normalizer_pos (t := t) (x := x) ha haR hell
      (by norm_num : (0:ℝ) ≤ 0) (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1:ℝ) ≤ 1)
      (by norm_num : (1:ℝ) ≤ 2)

theorem tail_core_posterior_mean_cross {a R ell t x : ℝ}
    (ha : 0 < a) (haR : a < R) (hell : 0 < ell) (hella : ell ≤ a) :
    (∫ u in a..R, tailGaussianLikelihood t x u*tailCoreDensity a R ell u*u) *
      (∫ u in a..R, tailGaussianLikelihood t x u*((Real.log (R/a))⁻¹/u)) ≤
    (∫ u in a..R, tailGaussianLikelihood t x u*((Real.log (R/a))⁻¹/u)*u) *
      (∫ u in a..R, tailGaussianLikelihood t x u*tailCoreDensity a R ell u) := by
  let P := currentTailPosterior a R ell 0 1 t x
  let r := tailCoreRatio a R ell
  let Z := ∫ u in a..R, tailGaussianLikelihood t x u*tailCoreDensity a R ell u
  let := isProbabilityMeasure_currentTailPosterior (t := t) (x := x) ha haR hell
    (by norm_num : (0:ℝ) ≤ 0) (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num : (1:ℝ) ≤ 1) (by norm_num : (1:ℝ) ≤ 2)
  have hi {g : ℝ → ℝ} (hg : Continuous g) : Integrable g P :=
    currentTailPosterior_integrable_continuous ha haR hell
      (by norm_num : (0:ℝ) ≤ 0) (by norm_num : (0:ℝ) ≤ 1/4)
      (by norm_num : (1:ℝ) ≤ 1) (by norm_num : (1:ℝ) ≤ 2) hg
  have hS : ∀ᵐ y ∂P, y ∈ Icc a R :=
    (tilted_absolutelyContinuous _ _).ae_le (currentTailScalarLaw_ae_mem a R ell 0 1)
  have hc : Continuous r := continuous_tailCoreRatio ha R ell
  have hh := integral_mul_ge_of_monotoneOn P hS (monotone_id.monotoneOn _)
    ((monotone_tailCoreRatio ha haR hell hella).monotoneOn _)
    (hi continuous_id) (hi hc) (hi (continuous_id.mul hc))
  have h0 := tailCorePosterior_integral (t := t) (x := x) ha haR hell continuous_id
  have h1 := tailCorePosterior_integral (t := t) (x := x) ha haR hell hc
  have h2 := tailCorePosterior_integral (t := t) (x := x) ha haR hell (continuous_id.mul hc)
  simp only [id_eq,Pi.mul_apply] at hh h0 h2
  rw [h0,h1,h2] at hh
  have hr0 : (∫ u in a..R, tailGaussianLikelihood t x u*tailCoreDensity a R ell u*r u) =
      ∫ u in a..R, tailGaussianLikelihood t x u*((Real.log (R/a))⁻¹/u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le haR.le] at hu
    calc
      _ = tailGaussianLikelihood t x u*(r u*tailCoreDensity a R ell u) := by ring
      _ = _ := by rw [tailCoreRatio_mul_density ha haR hell hu.1]
  have hr1 : (∫ u in a..R, tailGaussianLikelihood t x u*tailCoreDensity a R ell u*(u*r u)) =
      ∫ u in a..R, tailGaussianLikelihood t x u*((Real.log (R/a))⁻¹/u)*u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le haR.le] at hu
    calc
      _ = tailGaussianLikelihood t x u*(r u*tailCoreDensity a R ell u)*u := by ring
      _ = _ := by rw [tailCoreRatio_mul_density ha haR hell hu.1]
  rw [hr0,hr1] at hh
  have hZ : 0 < Z := tailCoreGaussianMass_pos ha haR hell
  rw [div_mul_div_comm] at hh
  have hh' := (div_le_div_iff₀ (mul_pos hZ hZ) hZ).mp hh
  apply (mul_le_mul_iff_right₀ hZ).mp
  convert hh' using 1 <;> ring

end DiffusionLower.CurrentManuscript
