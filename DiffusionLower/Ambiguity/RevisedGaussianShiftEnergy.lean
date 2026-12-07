import DiffusionLower.Ambiguity.MixtureDensity
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Exact squared likelihood cost under translated physical Gaussians. -/

noncomputable section
open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.Ambiguity.Revised

variable {d : ℕ}

private theorem gaussianKernel_full {t : ℝ} (ht : 0 < t) (a : Euc d) :
    (∫⁻ x, ENNReal.ofReal (gaussianKernel d t (x-a)) ∂volume) = 1 := by
  let _ := isProbabilityMeasure_smoothed (Measure.dirac a) t
  have h := congrArg (fun μ : Measure (Euc d) => μ Set.univ)
    (smoothed_dirac_eq_withDensity ht a)
  simpa only [measure_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    using h.symm

theorem gaussianKernel_integrable {t : ℝ} (ht : 0 < t) (a : Euc d) :
    Integrable (fun x => gaussianKernel d t (x-a)) volume := by
  constructor
  · unfold gaussianKernel
    fun_prop
  · rw [hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun x => (gaussianKernel_pos ht (x-a)).le),gaussianKernel_full ht]
    exact ENNReal.one_lt_top

theorem gaussianKernel_integral {t : ℝ} (ht : 0 < t) (a : Euc d) :
    (∫ x, gaussianKernel d t (x-a) ∂volume) = 1 := by
  have h := ofReal_integral_eq_lintegral_ofReal (gaussianKernel_integrable ht a)
    (Filter.Eventually.of_forall fun x => (gaussianKernel_pos ht (x-a)).le)
  rw [gaussianKernel_full ht] at h
  have hn : 0 ≤ ∫ x : Euc d, gaussianKernel d t (x-a) ∂volume :=
    integral_nonneg (fun x => (gaussianKernel_pos ht (x-a)).le)
  have hh := congrArg ENNReal.toReal h
  rwa [ENNReal.toReal_ofReal hn,ENNReal.toReal_one] at hh

theorem gaussianKernel_square_div {t : ℝ} (ht : 0 < t) (a b x : Euc d) :
    gaussianKernel d t (x-b)^2 / gaussianKernel d t (x-a) =
      Real.exp (‖b-a‖^2/t)*gaussianKernel d t (x-(b+(b-a))) := by
  have h := parallelogram_law_with_norm ℝ (x-b) (b-a)
  rw [show (x-b)+(b-a)=x-a by abel,
    show (x-b)-(b-a)=x-(b+(b-a)) by abel] at h
  let c := (2 * Real.pi * t)^(-(d:ℝ)/2)
  have hc : c ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  change (c*Real.exp (-‖x-b‖^2/(2*t)))^2/(c*Real.exp (-‖x-a‖^2/(2*t))) =
    Real.exp (‖b-a‖^2/t)*(c*Real.exp (-‖x-(b+(b-a))‖^2/(2*t)))
  rw [show ∀ u v : ℝ, (c*Real.exp u)^2/(c*Real.exp v) =
      c*(Real.exp u)^2/Real.exp v by
    intro u v; field_simp [hc,(Real.exp_pos v).ne']]
  rw [← Real.exp_nat_mul _ 2,mul_div_assoc,← Real.exp_sub,mul_left_comm,← Real.exp_add]
  have he : (2:ℝ)*(-‖x-b‖^2/(2*t)) - (-‖x-a‖^2/(2*t)) =
      ‖b-a‖^2/t + (-‖x-(b+(b-a))‖^2/(2*t)) := by
    field_simp [ht.ne']
    linarith only [h]
  norm_cast
  rw [he]

/-- Exact chi-square cost of translating a single Gaussian, in the direction
needed by the source's signed two-atom comparison. -/
theorem gaussianKernel_shift_chiSquare {t : ℝ} (ht : 0 < t) (a b : Euc d) :
    Integrable (fun x => (gaussianKernel d t (x-a)-gaussianKernel d t (x-b))^2/
      gaussianKernel d t (x-a)) volume ∧
    (∫ x, (gaussianKernel d t (x-a)-gaussianKernel d t (x-b))^2/
      gaussianKernel d t (x-a) ∂volume) =
        Real.exp (‖b-a‖^2/t)-1 := by
  let A := fun x => gaussianKernel d t (x-a)
  let B := fun x => gaussianKernel d t (x-b)
  let C := fun x => gaussianKernel d t (x-(b+(b-a)))
  let e := Real.exp (‖b-a‖^2/t)
  have h (x : Euc d) : (A x-B x)^2/A x = A x-2*B x+e*C x := by
    have hp : A x ≠ 0 := (gaussianKernel_pos ht _).ne'
    rw [← gaussianKernel_square_div ht a b x]
    change (A x-B x)^2/A x = A x-2*B x+(B x)^2/A x
    field_simp [hp]
    ring
  have ia : Integrable A volume := gaussianKernel_integrable ht a
  have ib : Integrable B volume := gaussianKernel_integrable ht b
  have ic : Integrable C volume := gaussianKernel_integrable ht _
  change Integrable (fun x => (A x-B x)^2/A x) volume ∧
    (∫ x, (A x-B x)^2/A x ∂volume) = e-1
  simp_rw [h]
  refine ⟨(ia.sub (ib.const_mul 2)).add (ic.const_mul e),?_⟩
  change (∫ x, (A - fun x => 2*B x) x + e*C x ∂volume) = _
  have hia : (∫ x, A x ∂volume) = 1 := gaussianKernel_integral ht a
  have hib : (∫ x, B x ∂volume) = 1 := gaussianKernel_integral ht b
  have hic : (∫ x, C x ∂volume) = 1 := gaussianKernel_integral ht (b+(b-a))
  rw [integral_add (ia.sub (ib.const_mul 2)) (ic.const_mul e)]
  change (∫ x, A x-2*B x ∂volume) + (∫ x, e*C x ∂volume) = _
  rw [integral_sub ia (ib.const_mul 2),integral_const_mul,integral_const_mul, hia,hib,hic]
  ring

end DiffusionLower.Ambiguity.Revised
