import DiffusionLower.Revision20261203.LogUniformEnergy
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! A direct one-dimensional proof step for preservation of log-concavity
under Gaussian convolution. The test is the actual centered posterior
coordinate; the load-bearing covariance has the correct (negative) sign
pointwise after subtracting the score at the posterior mean. -/

open MeasureTheory Set Filter
open scoped Topology

namespace DiffusionLower.Revision20261203

theorem ambient_posterior_variance_le_noise {p a : ℝ → ℝ} {x t m : ℝ}
    (ht : 0 < t) (hp : ∀ y, 0 ≤ p y)
    (hP : Integrable p) (hMass : (∫ y, p y) = 1)
    (hM : Integrable (fun y => (y-m)*p y)) (hMean : (∫ y, (y-m)*p y) = 0)
    (hV : Integrable (fun y => (y-m)^2*p y))
    (hA : Integrable (fun y => (y-m)*a y*p y)) (ha : Antitone a)
    (hpD : ∀ y, HasDerivAt p (p y*((x-y)/t+a y)) y)
    (hEnd1 : Tendsto (fun y => (y-m)*p y) atBot (𝓝 0))
    (hEnd2 : Tendsto (fun y => (y-m)*p y) atTop (𝓝 0)) :
    (∫ y, (y-m)^2*p y) ≤ t := by
  let F := fun y => (y-m)*p y
  let G := fun y => p y + (x-m)/t*F y - (1/t)*((y-m)^2*p y) + (y-m)*a y*p y
  have hd (y : ℝ) : HasDerivAt F (G y) y := by
    apply (((hasDerivAt_id y).sub_const m).mul (hpD y)).congr_deriv
    unfold G F
    simp only [id_eq, one_mul]
    ring
  have hi : Integrable G := ((hP.add (hM.const_mul _)).sub (hV.const_mul _)).add hA
  have hI := integral_of_hasDerivAt_of_tendsto hd hi hEnd1 hEnd2
  have hCov : (∫ y, (y-m)*a y*p y) ≤ 0 := by
    let V := fun y => a m*((y-m)*p y)
    have hLE (y : ℝ) : (y-m)*a y*p y ≤ V y := by
      have H : (y-m)*(a y-a m) ≤ 0 := by
        rcases le_total y m with hl | hr
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl)
            (sub_nonneg.mpr (ha hl))
        · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr)
            (sub_nonpos.mpr (ha hr))
      have j := mul_nonpos_of_nonpos_of_nonneg H (hp y)
      unfold V
      nlinarith
    calc
      _ ≤ ∫ y, V y := integral_mono hA (hM.const_mul _) hLE
      _ = _ := by unfold V; rw [integral_const_mul, hMean, mul_zero]
  have hN : Integrable (fun y => p y+(x-m)/t*((y-m)*p y)) :=
    hP.add (hM.const_mul _)
  have hN' : Integrable (fun y => p y+(x-m)/t*((y-m)*p y) -
      (1/t)*((y-m)^2*p y)) := hN.sub (hV.const_mul _)
  unfold G F at hI
  rw [integral_add hN' hA,
    integral_sub hN (hV.const_mul _),
    integral_add hP (hM.const_mul _), integral_const_mul, integral_const_mul,
    hMass, hMean, mul_zero, add_zero, sub_self] at hI
  have h := (div_le_iff₀ ht).1 (show (∫ y, (y-m)^2*p y)/t ≤ 1 by
    rw [div_eq_mul_inv, mul_comm, ← one_div]
    linarith [hI,hCov])
  simpa only [one_mul] using h

end DiffusionLower.Revision20261203
