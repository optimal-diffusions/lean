import DiffusionLower.Revision20261203.AmbientLogisticGaussian
import DiffusionLower.Revision20261203.AmbientMixtureEnergy

/-! The manuscript's ambient logistic Gaussian mixtures, with their exact
normalized score discrepancy. This is valid at every positive variance,
without a compact-radius or a dimension-dependent loss. -/

open MeasureTheory Real

namespace DiffusionLower.Revision20261203

theorem ambient_logistic_gaussian_pos {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    0 < ambientLogisticGaussian s t x := by
  let _ := ambient_logistic_probability hs
  unfold ambientLogisticGaussian
  exact mul_pos (inv_pos.mpr (sqrt_pos.mpr (by positivity)))
    (ambient_gaussian_normalizer_pos _ ht x)

theorem ambient_logistic_gaussian_hasDerivAt {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x : ℝ) :
    HasDerivAt (ambientLogisticGaussian s t)
      (ambientLogisticGaussian s t x*ambientGaussianScore (ambientLogisticLaw s) t x) x := by
  let μ := ambientLogisticLaw s
  let _ : IsProbabilityMeasure μ := ambient_logistic_probability hs
  let Z := ambientGaussianZ μ t
  let c := (sqrt (2*Real.pi*t))⁻¹
  have hZ (z : ℝ) : 0 < Z z := ambient_gaussian_normalizer_pos μ ht z
  have he : (fun z => exp (log (Z z))) = Z := funext (fun z => exp_log (hZ z))
  have HD := (ambient_gaussian_log_score μ ht (ambient_logistic_L1_L2 hs).1 x).exp
  change HasDerivAt (fun z => exp (log (Z z)))
    (exp (log (Z x))*ambientGaussianScore μ t x) x at HD
  rw [he, exp_log (hZ x)] at HD
  exact (HD.const_mul c).congr_deriv (by unfold ambientLogisticGaussian; change
    c*(Z x*ambientGaussianScore μ t x) = (c*Z x)*ambientGaussianScore μ t x; ring)

theorem ambient_logistic_mixture_integrated_score {s t r R b β h : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hrR : r ≤ R) (hb : 0 ≤ b)
    (hβ0 : 0 ≤ β) (hβ : β ≤ 1/3) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    let p := ambientMixture (ambientLogisticGaussian s t) r R b β 0
    let q := ambientMixture (ambientLogisticGaussian s t) r R b β h
    let F := fun x => t*q x*(deriv (fun z => log (q z)) x - deriv (fun z => log (p z)) x)^2
    Integrable F ∧ (∫ x, F x) ≤ 5*h^2*b := by
  obtain ⟨hi,hI⟩ := ambient_logistic_gaussian_mass hs ht
  exact ambient_mixture_energy ht hr hrR hb hβ0 hβ hh0 hh1
    (ambient_logistic_gaussian_pos hs ht) hi hI (ambient_logistic_gaussian_hasDerivAt hs ht)
    (fun x => (ambient_logistic_gaussian_score_slopes hs ht x).1)
    (fun x => (ambient_logistic_gaussian_score_slopes hs ht x).2.2)
    (fun x => (ambient_logistic_gaussian_score_slopes hs ht x).2.1)

end DiffusionLower.Revision20261203
