import DiffusionLower.CurrentManuscript.TailObservationMGF

/-! Exponential-moment control of the actual observed truncated-exponential core. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

namespace DiffusionLower.CurrentManuscript

theorem tailCore_half_exp_moment {a R ell : ℝ} (haR : a < R) (hell : 0 < ell) :
    (∫ y, Real.exp ((y-a)/(2*ell)) ∂tailCoreLaw a R ell) ≤ 2 := by
  rw [(tailCoreLaw_integral haR hell (by fun_prop : Continuous (fun y : ℝ => Real.exp ((y-a)/(2*ell))))).2]
  have hZ := tailCoreNormalizer_pos haR hell
  have he : (fun y => tailCoreDensity a R ell y*Real.exp ((y-a)/(2*ell)))=
      fun y => Real.exp (-(y-a)/(2*ell))/tailCoreNormalizer a R ell := by
    funext y
    unfold tailCoreDensity
    rw [div_mul_eq_mul_div,← Real.exp_add]
    congr 2
    field_simp
    ring
  rw [he,intervalIntegral.integral_div,integral_tail_core_weight (by positivity : 0 < 2*ell)]
  apply (div_le_iff₀ hZ).mpr
  have hspan : 0 < R-a := sub_pos.mpr haR
  have harg : -(R-a)/ell ≤ -(R-a)/(2*ell) := by
    apply (div_le_div_iff₀ hell (by positivity)).mpr
    nlinarith
  have he := Real.exp_le_exp.mpr harg
  unfold tailCoreNormalizer
  nlinarith [mul_nonneg hell.le (sub_nonneg.mpr he)]

theorem tailCore_mgf_half {a R ell : ℝ} (haR : a < R) (hell : 0 < ell) :
    mgf (fun y => y) (tailCoreLaw a R ell) (1/(2*ell)) ≤ 2*Real.exp (a/(2*ell)) := by
  have he : (fun y : ℝ => Real.exp ((1/(2*ell))*y))=
      fun y => Real.exp (a/(2*ell))*Real.exp ((y-a)/(2*ell)) := by
    funext y
    rw [← Real.exp_add]
    congr 1
    ring
  unfold mgf
  rw [he,integral_const_mul]
  have hh := mul_le_mul_of_nonneg_left (tailCore_half_exp_moment haR hell) (Real.exp_pos (a/(2*ell))).le
  simpa only [mul_comm] using hh

theorem scalarObservation_core_tail {a R ell δ v : ℝ} (haR : a < R) (hell : 0 < ell)
    (hδ : 0 ≤ δ) :
    (scalarObservation (tailCoreLaw a R ell) δ).real (Ici v) ≤
      2*Real.exp (a/(2*ell)+δ/(8*ell^2)-v/(2*ell)) := by
  let := isProbabilityMeasure_tailCoreLaw haR hell
  let := isProbabilityMeasure_scalarObservation (tailCoreLaw a R ell) δ
  have hi : Integrable (fun y : ℝ => Real.exp ((1/(2*ell))*y)) (tailCoreLaw a R ell) :=
    (tailCoreLaw_integral haR hell (by fun_prop)).1
  have hh := measure_ge_le_exp_mul_mgf (X := fun y : ℝ => y)
    (μ := scalarObservation (tailCoreLaw a R ell) δ) v
    (show 0 ≤ 1/(2*ell) by positivity) (scalarObservation_exp_integrable _ hi)
  change (scalarObservation (tailCoreLaw a R ell) δ).real (Ici v) ≤ _ at hh
  rw [scalarObservation_mgf _ hδ] at hh
  have hm := mul_le_mul_of_nonneg_left (tailCore_mgf_half haR hell) (Real.exp_pos (-(1/(2*ell))*v)).le
  have hm' := mul_le_mul_of_nonneg_right hm (Real.exp_pos (δ*(1/(2*ell))^2/2)).le
  rw [← mul_assoc] at hh
  apply hh.trans (hm'.trans_eq ?_)
  calc
    _ = 2*(Real.exp (-(1/(2*ell))*v)*Real.exp (a/(2*ell))*Real.exp (δ*(1/(2*ell))^2/2)) := by ring
    _ = 2*Real.exp (-(1/(2*ell))*v+a/(2*ell)+δ*(1/(2*ell))^2/2) := by rw [← Real.exp_add,← Real.exp_add]
    _ = _ := by
      congr 1
      congr 1
      field_simp
      ring

theorem scalarObservation_physical_core_tail {δ R v : ℝ}
    (hδ : 0 < δ) (haR : Real.sqrt δ/4 < R) :
    (scalarObservation (tailCoreLaw (Real.sqrt δ/4) R (Real.sqrt δ/8)) δ).real (Ici v) ≤
      2*Real.exp (9-4*v/Real.sqrt δ) := by
  have hh := scalarObservation_core_tail (v := v) haR
    (show 0 < Real.sqrt δ/8 by positivity) hδ.le
  apply hh.trans_eq
  congr 1
  congr 1
  field_simp
  nlinarith [Real.sq_sqrt hδ.le]

end DiffusionLower.CurrentManuscript
