import DiffusionLower.CurrentManuscript.TailPosterior
import DiffusionLower.CurrentManuscript.MonotoneIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The actual tail-to-core density ratio is increasing along the support. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

namespace DiffusionLower.CurrentManuscript

def tailCoreRatio (a R ell y : ℝ) : ℝ :=
  (tailCoreNormalizer a R ell / Real.log (R/a)) *
    (Real.exp ((max a y-a)/ell) / max a y)

theorem continuous_tailCoreRatio {a : ℝ} (ha : 0 < a) (R ell : ℝ) :
    Continuous (tailCoreRatio a R ell) := by
  unfold tailCoreRatio
  apply Continuous.const_mul
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro y
  exact (ha.trans_le (le_max_left _ _)).ne'

private theorem exp_div_hasDerivAt {a ell y : ℝ} (hy : 0 < y) (hell : 0 < ell) :
    HasDerivAt (fun u : ℝ => Real.exp ((u-a)/ell)/u)
      (Real.exp ((y-a)/ell)*(y-ell)/(ell*y^2)) y := by
  have h := (((hasDerivAt_id y).sub_const a).div_const ell).exp.div (hasDerivAt_id y) hy.ne'
  change HasDerivAt (fun u : ℝ => Real.exp ((u-a)/ell)/u)
    ((Real.exp ((y-a)/ell)*(1/ell)*y-Real.exp ((y-a)/ell)*1)/y^2) y at h
  apply h.congr_deriv
  field_simp

theorem monotone_tailCoreRatio {a R ell : ℝ} (ha : 0 < a) (haR : a < R)
    (hell : 0 < ell) (hella : ell ≤ a) : Monotone (tailCoreRatio a R ell) := by
  have hr : MonotoneOn (fun u : ℝ => Real.exp ((u-a)/ell)/u) (Ici a) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a)
    · exact ContinuousOn.div (by fun_prop) continuousOn_id (fun y hy => (ha.trans_le hy).ne')
    · intro y hy
      exact (exp_div_hasDerivAt (ha.trans_le (interior_subset hy)) hell).hasDerivWithinAt
    · intro y hy
      exact div_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr
        (hella.trans (interior_subset hy)))) (by positivity)
  have hJ : 0 < Real.log (R/a) := Real.log_pos ((one_lt_div ha).mpr haR)
  have hZ := tailCoreNormalizer_pos haR hell
  intro y z hyz
  dsimp only [tailCoreRatio]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hZ.le hJ.le)
  exact hr (show max a y ∈ Ici a from le_max_left a y)
    (show max a z ∈ Ici a from le_max_left a z) (max_le_max le_rfl hyz)

theorem tailCoreRatio_mul_density {a R ell y : ℝ} (ha : 0 < a) (haR : a < R)
    (hell : 0 < ell) (hy : a ≤ y) :
    tailCoreRatio a R ell y*tailCoreDensity a R ell y = (Real.log (R/a))⁻¹/y := by
  have hZ := (tailCoreNormalizer_pos haR hell).ne'
  have hJ := (Real.log_pos ((one_lt_div ha).mpr haR)).ne'
  have hy0 := (ha.trans_le hy).ne'
  unfold tailCoreRatio tailCoreDensity
  rw [max_eq_right hy]
  have hexp : Real.exp ((y-a)/ell)*Real.exp (-(y-a)/ell)=1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 1
    congr 1
    ring
  field_simp
  simpa only [neg_div] using hexp

theorem currentTailPosterior_integrable_continuous {a R ell β w t x : ℝ}
    (ha : 0 < a) (haR : a < R) (hell : 0 < ell) (hβ : 0 ≤ β) (hβ' : β ≤ 1/4)
    (hw : 1 ≤ w) (hw' : w ≤ 2) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable g (currentTailPosterior a R ell β w t x) := by
  have hL : Continuous (fun u : ℝ => Real.exp (-(x-u)^2/(2*t))) := by fun_prop
  have hi := (currentTailScalarLaw_integral_density ha haR hell hβ hβ' hw hw' hL).1
  exact (integrable_tilted_iff hi g).mpr
    (currentTailScalarLaw_integral_density ha haR hell hβ hβ' hw hw' (hL.smul hg)).1

end DiffusionLower.CurrentManuscript
