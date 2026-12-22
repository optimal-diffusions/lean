import DiffusionLower.CurrentManuscript.TailPosteriorMoment
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Probability.Moments.Variance

/-! The genuine Gaussian posterior of the current scalar tail prior. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

namespace DiffusionLower.CurrentManuscript

theorem currentTailScalarLaw_integral_density {a R ell β w : ℝ}
    (ha : 0 < a) (haR : a < R) (hell : 0 < ell) (hβ : 0 ≤ β) (hβ' : β ≤ 1/4)
    (hw : 1 ≤ w) (hw' : w ≤ 2) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable g (currentTailScalarLaw a R ell β w) ∧
      (∫ u, g u ∂currentTailScalarLaw a R ell β w) =
        ∫ u in a..R, tailScalarDensity a R ell β w u*g u := by
  obtain ⟨hi, hh⟩ := currentTailScalarLaw_integral ha haR hell hβ hβ' hw hw' hg
  refine ⟨hi, hh.trans ?_⟩
  have hc : IntervalIntegrable (fun u => tailCoreDensity a R ell u*g u) volume a R :=
    (by unfold tailCoreDensity; fun_prop : Continuous (fun u : ℝ => tailCoreDensity a R ell u*g u)).intervalIntegrable _ _
  have ht : IntervalIntegrable (fun u => g u/u) volume a R :=
    ContinuousOn.intervalIntegrable_of_Icc haR.le
      (hg.continuousOn.div continuousOn_id (fun u hu => (ha.trans_le hu.1).ne'))
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hc.const_mul (1-w*β)) (ht.const_mul (w*β/Real.log (R/a)))]
  apply intervalIntegral.integral_congr
  intro u _
  unfold tailScalarDensity
  ring

def currentTailPosterior (a R ell β w t x : ℝ) : Measure ℝ :=
  (currentTailScalarLaw a R ell β w).tilted (fun u => -(x-u)^2/(2*t))

theorem isProbabilityMeasure_currentTailPosterior {a R ell β w t x : ℝ}
    (ha : 0 < a) (haR : a < R) (hell : 0 < ell) (hβ : 0 ≤ β) (hβ' : β ≤ 1/4)
    (hw : 1 ≤ w) (hw' : w ≤ 2) :
    IsProbabilityMeasure (currentTailPosterior a R ell β w t x) := by
  let := isProbabilityMeasure_currentTailScalarLaw ha haR hell hβ hβ' hw hw'
  have hi := (currentTailScalarLaw_integral_density ha haR hell hβ hβ' hw hw'
    (by fun_prop : Continuous (fun u : ℝ => Real.exp (-(x-u)^2/(2*t))))).1
  exact isProbabilityMeasure_tilted hi

theorem currentTailPosterior_integral {a R ell β w t x : ℝ}
    (ha : 0 < a) (haR : a < R) (hell : 0 < ell) (hβ : 0 ≤ β) (hβ' : β ≤ 1/4)
    (hw : 1 ≤ w) (hw' : w ≤ 2) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ u, g u ∂currentTailPosterior a R ell β w t x) =
      (∫ u in a..R, tailGaussianLikelihood t x u*tailScalarDensity a R ell β w u*g u) /
        (∫ u in a..R, tailGaussianLikelihood t x u*tailScalarDensity a R ell β w u) := by
  have hL : Continuous (tailGaussianLikelihood t x) := by unfold tailGaussianLikelihood; fun_prop
  have hden := (currentTailScalarLaw_integral_density ha haR hell hβ hβ' hw hw' hL).2
  have hnum := (currentTailScalarLaw_integral_density ha haR hell hβ hβ' hw hw' (hL.mul hg)).2
  simp only [Pi.mul_apply] at hnum
  unfold currentTailPosterior
  rw [integral_tilted]
  simp only [smul_eq_mul]
  change (∫ u, (tailGaussianLikelihood t x u /
    (∫ v, tailGaussianLikelihood t x v ∂currentTailScalarLaw a R ell β w))*g u
      ∂currentTailScalarLaw a R ell β w) = _
  simp_rw [div_mul_eq_mul_div]
  rw [integral_div, hnum, hden]
  congr 1
  · apply intervalIntegral.integral_congr
    intro u _
    ring
  · apply intervalIntegral.integral_congr
    intro u _
    ring

theorem currentTailPosterior_normalizer_pos {a R ell β w t x : ℝ}
    (ha : 0 < a) (haR : a < R) (hell : 0 < ell) (hβ : 0 ≤ β) (hβ' : β ≤ 1/4)
    (hw : 1 ≤ w) (hw' : w ≤ 2) :
    0 < ∫ u in a..R, tailGaussianLikelihood t x u*tailScalarDensity a R ell β w u := by
  let := isProbabilityMeasure_currentTailScalarLaw ha haR hell hβ hβ' hw hw'
  have hL : Continuous (tailGaussianLikelihood t x) := by unfold tailGaussianLikelihood; fun_prop
  obtain ⟨hi, hh⟩ := currentTailScalarLaw_integral_density ha haR hell hβ hβ' hw hw' hL
  have hp : 0 < ∫ u, tailGaussianLikelihood t x u ∂currentTailScalarLaw a R ell β w := integral_exp_pos hi
  rw [hh] at hp
  simpa only [mul_comm] using hp

theorem currentTailPosterior_physical_second {δ R β w t x : ℝ}
    (hδ : 0 < δ) (haR : Real.sqrt δ/4 < R) (ht : 0 < t)
    (hJ : 1 ≤ Real.log (R/(Real.sqrt δ/4))) (hβ : 0 < β) (hβ' : β ≤ 1/4)
    (hlogβ : -Real.log β ≤ 2*Real.log (R/(Real.sqrt δ/4))) (hw : 1 ≤ w) (hw' : w ≤ 2) :
    let a := Real.sqrt δ/4
    let z := Revision20261203.compactCutCenter a R x
    (∫ u, (u-z)^2 ∂currentTailPosterior a R (Real.sqrt δ/8) β w t x) ≤
      128*t*(1+min (t/δ) (Real.log (R/a))) := by
  dsimp only
  have ha : 0 < Real.sqrt δ/4 := by positivity
  have hell : 0 < Real.sqrt δ/8 := by positivity
  rw [currentTailPosterior_integral ha haR hell hβ.le hβ' hw hw' (by fun_prop)]
  apply (div_le_iff₀ (currentTailPosterior_normalizer_pos ha haR hell hβ.le hβ' hw hw')).mpr
  have hh := tail_physical_posterior_centered_second (x := x) hδ haR ht hJ hβ hβ' hlogβ hw hw'
  simpa only [mul_comm, mul_left_comm, mul_assoc] using hh

theorem currentTailPosterior_physical_variance {δ R β w t x : ℝ}
    (hδ : 0 < δ) (haR : Real.sqrt δ/4 < R) (ht : 0 < t)
    (hJ : 1 ≤ Real.log (R/(Real.sqrt δ/4))) (hβ : 0 < β) (hβ' : β ≤ 1/4)
    (hlogβ : -Real.log β ≤ 2*Real.log (R/(Real.sqrt δ/4))) (hw : 1 ≤ w) (hw' : w ≤ 2) :
    variance id (currentTailPosterior (Real.sqrt δ/4) R (Real.sqrt δ/8) β w t x) ≤
      128*t*(1+min (t/δ) (Real.log (R/(Real.sqrt δ/4)))) := by
  let := isProbabilityMeasure_currentTailPosterior (t := t) (x := x)
    (a := Real.sqrt δ/4) (ell := Real.sqrt δ/8) (by positivity) haR (by positivity) hβ.le hβ' hw hw'
  let z := Revision20261203.compactCutCenter (Real.sqrt δ/4) R x
  have hh := variance_le_expectation_sq (μ := currentTailPosterior (Real.sqrt δ/4) R (Real.sqrt δ/8) β w t x)
    (X := fun u : ℝ => u-z) (by fun_prop)
  have hv := variance_sub_const (μ := currentTailPosterior (Real.sqrt δ/4) R (Real.sqrt δ/8) β w t x)
    (X := id) (by fun_prop) z
  simp only [id_eq] at hv
  rw [hv] at hh
  exact hh.trans (currentTailPosterior_physical_second hδ haR ht hJ hβ hβ' hlogβ hw hw')

end DiffusionLower.CurrentManuscript
