import DiffusionLower.CurrentManuscript.TailMidpoint

/-! The midpoint moment estimate specialized to the actual tail density.
No posterior-moment or density-ratio certificate is an input. -/

noncomputable section
open MeasureTheory Set
open scoped Interval

namespace DiffusionLower.CurrentManuscript

theorem tail_posterior_centered_second {a R β w t x : ℝ}
    (ha : 0 < a) (haR : a < R) (ht : 0 < t) (hJ : 1 ≤ Real.log (R/a))
    (hβ : 0 < β) (hβ' : β ≤ 1/4) (hlogβ : -Real.log β ≤ 2*Real.log (R/a))
    (hw : 1 ≤ w) (hw' : w ≤ 2) :
    let z := Revision20261203.compactCutCenter a R x
    (∫ u in a..R, (u-z)^2*tailGaussianLikelihood t x u*tailScalarDensity a R (a/2) β w u) ≤
      4*t*(Real.log 2+min (2*t/a^2) (8*Real.log (R/a))) *
        (∫ u in a..R, tailGaussianLikelihood t x u*tailScalarDensity a R (a/2) β w u) := by
  have hell : 0 < a/2 := by positivity
  have hh := midpoint_posterior_second_moment (x := x) haR.le hell ht
    (tailScalarDensity a R (a/2) β w) (continuousOn_tailScalarDensity ha)
    (fun u hu => (tailScalarDensity_pos ha haR hell hβ.le hβ' hw hw' (ha.trans_le hu.1)).le)
    (fun u hu z hz => tailScalarDensity_midpoint_ratio ha haR hell (by linarith)
      hβ.le hβ' hw hw' hu hz)
    (fun u hu v hv => tailScalarDensity_uniform_ratio ha haR hJ hβ hβ' hlogβ hw hw' hu hv)
  have he : t/(2*(a/2)^2) = 2*t/a^2 := by field_simp
  simpa only [he] using hh

theorem tail_physical_posterior_centered_second {δ R β w t x : ℝ}
    (hδ : 0 < δ) (haR : Real.sqrt δ/4 < R) (ht : 0 < t)
    (hJ : 1 ≤ Real.log (R/(Real.sqrt δ/4)))
    (hβ : 0 < β) (hβ' : β ≤ 1/4)
    (hlogβ : -Real.log β ≤ 2*Real.log (R/(Real.sqrt δ/4)))
    (hw : 1 ≤ w) (hw' : w ≤ 2) :
    let a := Real.sqrt δ/4
    let z := Revision20261203.compactCutCenter a R x
    (∫ u in a..R, (u-z)^2*tailGaussianLikelihood t x u*
        tailScalarDensity a R (Real.sqrt δ/8) β w u) ≤
      128*t*(1+min (t/δ) (Real.log (R/a))) *
        (∫ u in a..R, tailGaussianLikelihood t x u*tailScalarDensity a R (Real.sqrt δ/8) β w u) := by
  dsimp only
  let a := Real.sqrt δ/4
  let J := Real.log (R/a)
  have ha : 0 < a := by dsimp only [a]; positivity
  have hJ0 : 0 ≤ J := by dsimp only [J, a]; linarith
  have hell : Real.sqrt δ/8 = a/2 := by dsimp only [a]; ring
  rw [hell]
  have hh := tail_posterior_centered_second (x := x) ha haR ht hJ hβ hβ' hlogβ hw hw'
  have ha2 : a^2 = δ/16 := by dsimp only [a]; rw [div_pow, Real.sq_sqrt hδ.le]; norm_num
  have he : 2*t/a^2 = 32*t/δ := by rw [ha2]; ring
  simp only [he] at hh
  have hmin : min (32*t/δ) (8*J) ≤ 32*min (t/δ) J := by
    by_cases hle : t/δ ≤ J
    · rw [min_eq_left hle]
      exact (min_le_left _ _).trans_eq (by ring)
    · rw [min_eq_right (le_of_not_ge hle)]
      exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right (by norm_num : (8:ℝ) ≤ 32) hJ0)
  have hcoef : 4*t*(Real.log 2+min (32*t/δ) (8*J)) ≤ 128*t*(1+min (t/δ) J) := by
    have hlog : Real.log 2 ≤ 1 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      norm_num at hh
      exact hh
    have hb : Real.log 2+min (32*t/δ) (8*J) ≤ 32*(1+min (t/δ) J) := by linarith
    exact (mul_le_mul_of_nonneg_left hb (show 0 ≤ 4*t by positivity)).trans_eq (by ring)
  have hZ : 0 ≤ ∫ u in a..R, tailGaussianLikelihood t x u*tailScalarDensity a R (a/2) β w u := by
    apply intervalIntegral.integral_nonneg haR.le
    intro u hu
    exact mul_nonneg (Real.exp_pos _).le
      (tailScalarDensity_pos ha haR (by positivity) hβ.le hβ' hw hw' (ha.trans_le hu.1)).le
  exact hh.trans (mul_le_mul_of_nonneg_right hcoef hZ)

end DiffusionLower.CurrentManuscript
