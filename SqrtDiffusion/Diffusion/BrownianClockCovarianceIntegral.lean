import SqrtDiffusion.Algorithm.Execution.CorrectorClock
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Deterministic covariance identity for the exponential clock

The literal damped clock kernel and its ordinary interval integrals give
`min s t`. This is a scalar calculus statement, not an identification of any
stochastic process or simulator law. The only strictly positive parameter is
`eta`; both time endpoints may be zero.
-/

noncomputable section
open MeasureTheory Set
open SqrtDiffusion.Algorithm.Execution

namespace SqrtDiffusion.Diffusion

def dampedClockCovariance (eta s t : ℝ) : ℝ :=
  Real.exp (-eta*s) * (Real.exp (-eta*t) *
    min (correctorClock eta s) (correctorClock eta t))

theorem dampedClockCovariance_symm (eta s t : ℝ) :
    dampedClockCovariance eta s t = dampedClockCovariance eta t s := by
  simp only [dampedClockCovariance, min_comm]
  ring

theorem continuous_dampedClockCovariance (eta : ℝ) :
    Continuous (fun p : ℝ × ℝ => dampedClockCovariance eta p.1 p.2) := by
  unfold dampedClockCovariance correctorClock
  fun_prop

theorem intervalIntegrable_dampedClockCovariance_left (eta t a b : ℝ) :
    IntervalIntegrable (fun s => dampedClockCovariance eta s t) volume a b :=
  ((continuous_dampedClockCovariance eta).comp
    (continuous_id.prodMk continuous_const)).intervalIntegrable a b

theorem intervalIntegrable_dampedClockCovariance_right (eta s a b : ℝ) :
    IntervalIntegrable (dampedClockCovariance eta s) volume a b :=
  ((continuous_dampedClockCovariance eta).comp
    (continuous_const.prodMk continuous_id)).intervalIntegrable a b

theorem integrableOn_dampedClockCovariance_rectangle (eta a b c d : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => dampedClockCovariance eta p.1 p.2)
      (uIoc a b ×ˢ uIoc c d) := by
  exact ((continuous_dampedClockCovariance eta).continuousOn.integrableOn_compact
    (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

theorem integral_integral_dampedClockCovariance_swap (eta a b c d : ℝ) :
    (∫ u in a..b, ∫ v in c..d, dampedClockCovariance eta u v) =
      ∫ v in c..d, ∫ u in a..b, dampedClockCovariance eta u v :=
  intervalIntegral_intervalIntegral_swap
    (integrableOn_dampedClockCovariance_rectangle eta a b c d)

theorem dampedClockCovariance_of_le {eta s t : ℝ} (heta : 0 < eta) (hst : s ≤ t) :
    dampedClockCovariance eta s t =
      Real.exp (-eta*t) * (Real.exp (eta*s) - Real.exp (-eta*s)) / (2*eta) := by
  have he : Real.exp (-eta*s) * Real.exp (2*eta*s) = Real.exp (eta*s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [dampedClockCovariance, min_eq_left ((correctorClock_strictMono heta).monotone hst),
    correctorClock]
  calc
    _ = Real.exp (-eta*t) *
        (Real.exp (-eta*s) * Real.exp (2*eta*s) - Real.exp (-eta*s)) / (2*eta) := by ring
    _ = _ := by rw [he]

theorem dampedClockCovariance_of_ge {eta s t : ℝ} (heta : 0 < eta) (hts : t ≤ s) :
    dampedClockCovariance eta s t =
      Real.exp (-eta*s) * (Real.exp (eta*t) - Real.exp (-eta*t)) / (2*eta) := by
  rw [dampedClockCovariance_symm, dampedClockCovariance_of_le heta hts]

private theorem integral_exp_mul (c a b : ℝ) (hc : c ≠ 0) :
    (∫ u in a..b, Real.exp (c*u)) = (Real.exp (c*b) - Real.exp (c*a)) / c := by
  rw [intervalIntegral.integral_comp_mul_left (f := Real.exp) hc,
    integral_exp]
  simp [smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem dampedClockCovariance_row_integral_of_le {eta s t : ℝ}
    (heta : 0 < eta) (hs : 0 ≤ s) (hst : s ≤ t) :
    dampedClockCovariance eta s t + eta * (∫ u in 0..s, dampedClockCovariance eta u t) =
      (Real.exp (eta*s) - 1) * Real.exp (-eta*t) / eta := by
  have hi : (∫ u in 0..s, dampedClockCovariance eta u t) =
      Real.exp (-eta*t) *
        ((Real.exp (eta*s) - 1) / eta - (Real.exp (-eta*s) - 1) / (-eta)) / (2*eta) := by
    calc
      _ = ∫ u in 0..s,
          Real.exp (-eta*t) * (Real.exp (eta*u) - Real.exp (-eta*u)) / (2*eta) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le hs] at hu
        exact dampedClockCovariance_of_le heta (hu.2.trans hst)
      _ = _ := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub
            ((by fun_prop : Continuous (fun u : ℝ => Real.exp (eta*u))).intervalIntegrable 0 s)
            ((by fun_prop : Continuous (fun u : ℝ => Real.exp (-eta*u))).intervalIntegrable 0 s),
          integral_exp_mul eta 0 s (ne_of_gt heta),
          integral_exp_mul (-eta) 0 s (neg_ne_zero.mpr (ne_of_gt heta))]
        simp
  rw [dampedClockCovariance_of_le heta hst, hi]
  field_simp [ne_of_gt heta]
  ring

theorem dampedClockCovariance_row_integral_of_ge {eta s t : ℝ}
    (heta : 0 < eta) (ht : 0 ≤ t) (hts : t ≤ s) :
    dampedClockCovariance eta s t + eta * (∫ u in 0..s, dampedClockCovariance eta u t) =
      (1 - Real.exp (-eta*t)) / eta := by
  have hi : (∫ u in t..s, dampedClockCovariance eta u t) =
      ((Real.exp (eta*t) - Real.exp (-eta*t)) / (2*eta)) *
        ((Real.exp (-eta*s) - Real.exp (-eta*t)) / (-eta)) := by
    calc
      _ = ∫ u in t..s, ((Real.exp (eta*t) - Real.exp (-eta*t)) / (2*eta)) *
          Real.exp (-eta*u) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le hts] at hu
        dsimp only
        rw [dampedClockCovariance_of_ge heta hu.1]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          integral_exp_mul (-eta) t s (neg_ne_zero.mpr (ne_of_gt heta))]
  calc
    _ = dampedClockCovariance eta t t + eta * (∫ u in 0..t, dampedClockCovariance eta u t) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_dampedClockCovariance_left eta t 0 t)
        (intervalIntegrable_dampedClockCovariance_left eta t t s), hi,
        dampedClockCovariance_of_ge heta hts, dampedClockCovariance_of_le heta le_rfl]
      field_simp [ne_of_gt heta]
      ring
    _ = (Real.exp (eta*t) - 1) * Real.exp (-eta*t) / eta :=
      dampedClockCovariance_row_integral_of_le heta ht le_rfl
    _ = _ := by
      rw [show -eta*t = -(eta*t) by ring, Real.exp_neg]
      field_simp [ne_of_gt heta]

/-- Closed form of the first Volterra primitive, continuous in both times. -/
def dampedClockRowPrimitive (eta s t : ℝ) : ℝ :=
  (Real.exp (eta * min s t) - 1) * Real.exp (-eta*t) / eta

theorem continuous_dampedClockRowPrimitive (eta : ℝ) :
    Continuous (fun p : ℝ × ℝ => dampedClockRowPrimitive eta p.1 p.2) := by
  unfold dampedClockRowPrimitive
  fun_prop

theorem dampedClockCovariance_row_integral {eta s t : ℝ}
    (heta : 0 < eta) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dampedClockCovariance eta s t + eta * (∫ u in 0..s, dampedClockCovariance eta u t) =
      dampedClockRowPrimitive eta s t := by
  rcases le_total s t with hst | hts
  · simpa [dampedClockRowPrimitive, min_eq_left hst] using
      dampedClockCovariance_row_integral_of_le heta hs hst
  · rw [dampedClockCovariance_row_integral_of_ge heta ht hts,
      dampedClockRowPrimitive, min_eq_right hts]
    rw [show -eta*t = -(eta*t) by ring, Real.exp_neg]
    field_simp

private theorem rowPrimitive_of_ge (eta s t : ℝ) (hts : t ≤ s) :
    dampedClockRowPrimitive eta s t = (1 - Real.exp (-eta*t)) / eta := by
  rw [dampedClockRowPrimitive, min_eq_right hts,
    show -eta*t = -(eta*t) by ring, Real.exp_neg]
  congr 1
  field_simp

private theorem integral_rowPrimitive_initial {eta s t : ℝ} (heta : 0 < eta)
    (ht : 0 ≤ t) (hts : t ≤ s) :
    (∫ v in 0..t, dampedClockRowPrimitive eta s v) =
      (t - (Real.exp (-eta*t) - 1) / (-eta)) / eta := by
  calc
    _ = ∫ v in 0..t, (1 - Real.exp (-eta*v)) / eta := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le ht] at hv
      exact rowPrimitive_of_ge eta s v (hv.2.trans hts)
    _ = _ := by
      rw [intervalIntegral.integral_div,
        intervalIntegral.integral_sub intervalIntegrable_const
          ((by fun_prop : Continuous (fun v : ℝ => Real.exp (-eta*v))).intervalIntegrable 0 t),
        integral_exp_mul (-eta) 0 t (neg_ne_zero.mpr (ne_of_gt heta))]
      simp

theorem dampedClockRowPrimitive_integral {eta s t : ℝ}
    (heta : 0 < eta) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dampedClockRowPrimitive eta s t + eta * (∫ v in 0..t, dampedClockRowPrimitive eta s v) =
      min s t := by
  rcases le_total t s with hts | hst
  · rw [min_eq_right hts, rowPrimitive_of_ge eta s t hts,
      integral_rowPrimitive_initial heta ht hts]
    field_simp [ne_of_gt heta]
    ring
  · have hi : (∫ v in s..t, dampedClockRowPrimitive eta s v) =
        ((Real.exp (eta*s) - 1) / eta) *
          ((Real.exp (-eta*t) - Real.exp (-eta*s)) / (-eta)) := by
      calc
        _ = ∫ v in s..t, ((Real.exp (eta*s) - 1) / eta) * Real.exp (-eta*v) := by
          apply intervalIntegral.integral_congr
          intro v hv
          rw [uIcc_of_le hst] at hv
          simp only [dampedClockRowPrimitive, min_eq_left hv.1]
          ring
        _ = _ := by
          rw [intervalIntegral.integral_const_mul,
            integral_exp_mul (-eta) s t (neg_ne_zero.mpr (ne_of_gt heta))]
    have hc : Continuous (dampedClockRowPrimitive eta s) :=
      (continuous_dampedClockRowPrimitive eta).comp (continuous_const.prodMk continuous_id)
    rw [min_eq_left hst, ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 s) (hc.intervalIntegrable s t),
      integral_rowPrimitive_initial heta hs le_rfl, hi,
      dampedClockRowPrimitive, min_eq_left hst]
    rw [show -eta*s = -(eta*s) by ring, show -eta*t = -(eta*t) by ring]
    simp only [Real.exp_neg]
    field_simp [ne_of_gt heta]
    ring

theorem intervalIntegrable_integral_dampedClockCovariance {eta s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    IntervalIntegrable (fun u => ∫ v in 0..t, dampedClockCovariance eta u v) volume 0 s := by
  have hi := integrableOn_dampedClockCovariance_rectangle eta 0 s 0 t
  simp only [uIoc_of_le hs, uIoc_of_le ht] at hi
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mpr
  simpa only [intervalIntegral.integral_of_le ht, IntegrableOn] using hi.integral_prod_left

/-- The literal four covariance terms have the Brownian scalar covariance.
No stochastic or simulator-law hypothesis is used. -/
theorem dampedClockCovariance_integral_identity (eta s t : ℝ)
    (heta : 0 < eta) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dampedClockCovariance eta s t
      + eta * (∫ v in 0..t, dampedClockCovariance eta s v)
      + eta * (∫ u in 0..s, dampedClockCovariance eta u t)
      + eta^2 * (∫ u in 0..s, ∫ v in 0..t,
          dampedClockCovariance eta u v) = min s t := by
  have hrow (u : ℝ) (hu : 0 ≤ u) :
      dampedClockCovariance eta u t + eta * (∫ v in 0..t, dampedClockCovariance eta u v) =
        dampedClockRowPrimitive eta t u := by
    simpa only [dampedClockCovariance_symm eta u] using
      (dampedClockCovariance_row_integral heta ht hu)
  have hi : (∫ u in 0..s, dampedClockRowPrimitive eta t u) =
      (∫ u in 0..s, dampedClockCovariance eta u t) +
        eta * (∫ u in 0..s, ∫ v in 0..t, dampedClockCovariance eta u v) := by
    calc
      _ = ∫ u in 0..s, (dampedClockCovariance eta u t +
          eta * (∫ v in 0..t, dampedClockCovariance eta u v)) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le hs] at hu
        exact (hrow u hu.1).symm
      _ = _ := by
        rw [intervalIntegral.integral_add
          (intervalIntegrable_dampedClockCovariance_left eta t 0 s)
          ((intervalIntegrable_integral_dampedClockCovariance hs ht).const_mul eta),
          intervalIntegral.integral_const_mul]
  have h := dampedClockRowPrimitive_integral heta ht hs
  rw [← hrow s hs, hi, min_comm t s] at h
  nlinarith only [h]

end SqrtDiffusion.Diffusion
