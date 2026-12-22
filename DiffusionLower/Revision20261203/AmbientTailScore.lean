import DiffusionLower.Revision20261203.LogUniformKernel
import DiffusionLower.Revision20261203.LogUniformEnergy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The actual one-sided log-uniform convolution identity for an
ambient background kernel with a monotone score and lower slope bound. -/

open MeasureTheory Real Set
open scoped Interval

namespace DiffusionLower.Revision20261203

theorem ambient_tail_signed_gap {K s sp : ℝ → ℝ} {t r R b x : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hrR : r ≤ R) (hb : 0 ≤ b)
    (hK : ∀ x, 0 ≤ K x) (hI : Integrable K) (hMass : (∫ y, K y)=1)
    (hKC : Continuous K)
    (hD : ∀ x, HasDerivAt s (sp x) x)
    (hs0 : ∀ x, sp x ≤ 0) (hs1 : ∀ x, -(1/t) ≤ sp x) :
    let G := logUniformTail (fun v => K v*s v) r R b x -
      logUniformTail K r R b x*s x
    0 ≤ G ∧ t*G ≤ b := by
  let F := fun u => K (x-u)*(s (x-u)-s x)/u
  have hsC : Continuous s := continuous_iff_continuousAt.2 (fun z => (hD z).continuousAt)
  have hI1 : IntervalIntegrable (fun u => K (x-u)*s (x-u)/u) volume r R :=
    logUniform_intervalIntegrable hr hrR (hKC.mul hsC) x
  have hI0 := logUniform_intervalIntegrable hr hrR hKC x
  have hJ : IntervalIntegrable (fun u => K (x-u)) volume r R :=
    (hKC.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  have hI2 : IntervalIntegrable F volume r R := by
    apply ContinuousOn.intervalIntegrable_of_Icc hrR
    exact (((hKC.comp (continuous_const.sub continuous_id)).mul
      ((hsC.comp (continuous_const.sub continuous_id)).sub continuous_const)).continuousOn.div
        continuousOn_id (fun u hu => (hr.trans_le hu.1).ne'))
  have he : logUniformTail (fun v => K v*s v) r R b x -
      logUniformTail K r R b x*s x = b*∫ u in r..R, F u := by
    unfold logUniformTail
    have H : (∫ u in r..R, F u) =
        ∫ u in r..R, K (x-u)*s (x-u)/u - (K (x-u)/u)*s x := by
      apply intervalIntegral.integral_congr
      intro u _
      change K (x-u)*(s (x-u)-s x)/u =
        K (x-u)*s (x-u)/u - K (x-u)/u*s x
      ring
    rw [H, intervalIntegral.integral_sub hI1 (hI0.mul_const _),
      intervalIntegral.integral_mul_const]
    ring
  rw [he]
  refine ⟨mul_nonneg hb (intervalIntegral.integral_nonneg hrR (fun u hu => ?_)), ?_⟩
  · exact div_nonneg (mul_nonneg (hK _) (score_translate_gap hD hs0 hs1 x u
      (hr.le.trans hu.1)).1) (hr.le.trans hu.1)
  · have hu : (∫ u in r..R, t*F u) ≤ ∫ u in r..R, K (x-u) := by
      apply intervalIntegral.integral_mono_on hrR (hI2.const_mul _) hJ
      intro u hu
      have hu0 : 0 < u := hr.trans_le hu.1
      have H := (score_translate_gap hD hs0 hs1 x u hu0.le).2
      calc
        t*F u ≤ t*(K (x-u)*(u/t)/u) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left H (hK _)) hu0.le) ht.le
        _ = _ := by field_simp [ht.ne', hu0.ne']
    rw [intervalIntegral.integral_const_mul] at hu
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left
      (hu.trans (logUniform_shift_integral_le_one hrR hI hK hMass x)) hb).trans_eq (mul_one _)

end DiffusionLower.Revision20261203
