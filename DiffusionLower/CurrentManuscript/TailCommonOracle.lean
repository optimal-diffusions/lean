import DiffusionLower.CurrentManuscript.TailScalarEnergy
import DiffusionLower.CurrentManuscript.TailPadding

/-! A literal common field for the actual two tail priors, with all-time normalized error. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

namespace DiffusionLower.CurrentManuscript
open Revision20261203

theorem currentTail_heat_positive {a R ell β w : ℝ}
    (ha : 0 < a) (haR : a < R) (hell : 0 < ell) (hβ : 0 ≤ β) (hβ' : β ≤ 1/4)
    (hw : 1 ≤ w) (hw' : w ≤ 2) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 < compactHeatDensity (currentTailScalarLaw a R ell β w) 1 t x := by
  let := isProbabilityMeasure_currentTailScalarLaw ha haR hell hβ hβ' hw hw'
  rw [compactHeatDensity_eq_tailHeatMoment _ ht]
  exact tailHeatMoment_positive _ ht x

theorem currentTail_heat_differentiable {a R ell β w : ℝ}
    (ha : 0 < a) (haR : a < R) (hell : 0 < ell) (hβ : 0 ≤ β) (hβ' : β ≤ 1/4)
    (hw : 1 ≤ w) (hw' : w ≤ 2) {t : ℝ} (ht : 0 < t) :
    Differentiable ℝ (compactHeatDensity (currentTailScalarLaw a R ell β w) 1 t) := by
  let := isProbabilityMeasure_currentTailScalarLaw ha haR hell hβ hβ' hw hw'
  have h1 := (currentTailScalarLaw_integral_density ha haR hell hβ hβ' hw hw' continuous_id).1
  have he : compactHeatDensity (currentTailScalarLaw a R ell β w) 1 t =
      fun x => tailHeatMoment (currentTailScalarLaw a R ell β w) t (fun _ => 1) x :=
    funext (compactHeatDensity_eq_tailHeatMoment _ ht)
  rw [he]
  exact fun x => (tailHeatMoment_density_hasDerivAt _ ht h1 x).differentiableAt

theorem currentTail_modelField_smooth {a R ell β w : ℝ}
    (ha : 0 < a) (haR : a < R) (hell : 0 < ell) (hβ : 0 ≤ β) (hβ' : β ≤ 1/4)
    (hw : 1 ≤ w) (hw' : w ≤ 2) :
    IsSmoothField 1 (compactModelField (currentTailScalarLaw a R ell β w) 1) := by
  let := isProbabilityMeasure_currentTailScalarLaw ha haR hell hβ hβ' hw hw'
  exact compact_model_field_smooth _ (currentTailScalarLaw_ae_mem_nonneg ha.le) 1
    (fun _ ht => currentTail_heat_positive ha haR hell hβ hβ' hw hw' ht)

theorem tail_model_common_energy {a R ell β t h : ℝ}
    (ha : 0 < a) (haR : a < R) (hell : 0 < ell) (hella : ell ≤ a)
    (hβ : 0 < β) (hβ' : β ≤ 1/4) (ht : 0 < t) (hh : 0 ≤ h) (hh' : h ≤ 1) :
    ENNReal.ofReal t*(∫⁻ x, ENNReal.ofReal
      (‖compactModelField (currentTailScalarLaw a R ell β 1) 1 t x-
        exactScore (compactModelPrior (currentTailScalarLaw a R ell β (1+h)) 1) t x‖^2)
      ∂smoothed (compactModelPrior (currentTailScalarLaw a R ell β (1+h)) 1) t) ≤
      ENNReal.ofReal (5*h^2*(β/Real.log (R/a))) := by
  let := isProbabilityMeasure_currentTailScalarLaw ha haR hell hβ.le hβ'
    (show 1 ≤ 1+h by linarith) (show 1+h ≤ 2 by linarith)
  have hD := currentTail_heat_differentiable ha haR hell hβ.le hβ'
    (show 1 ≤ 1+h by linarith) (show 1+h ≤ 2 by linarith) ht
  have hP := currentTail_heat_positive ha haR hell hβ.le hβ'
    (show 1 ≤ 1+h by linarith) (show 1+h ≤ 2 by linarith) ht
  have hm : Measurable (fun x =>
      (deriv (fun y => Real.log (compactHeatDensity (currentTailScalarLaw a R ell β (1+h)) 1 t y)) x-
        deriv (fun y => Real.log (compactHeatDensity (currentTailScalarLaw a R ell β 1) 1 t y)) x)^2) :=
    ((measurable_deriv _).sub (measurable_deriv _)).pow_const 2
  obtain ⟨hi,hhEnergy⟩ := tail_scalar_common_energy ha haR hell hella hβ hβ' ht hh hh'
  rw [compact_model_energy_identity _ _ ht hD hP hm hi]
  exact ENNReal.ofReal_le_ofReal hhEnergy

def currentTailOracle {d : ℕ} (hd : 1 ≤ d) (δ R β : ℝ) : Field d :=
  Dense.embeddedField hd 1
    (compactModelField (currentTailScalarLaw (Real.sqrt δ/4) R (Real.sqrt δ/8) β 1) 1)

theorem currentTailOracle_measurable {d : ℕ} (hd : 1 ≤ d) {δ R β : ℝ}
    (hδ : 0 < δ) (haR : Real.sqrt δ/4 < R) (hβ : 0 < β) (hβ' : β ≤ 1/4) :
    Measurable (currentTailOracle hd δ R β).onQueries := by
  apply Dense.measurable_embeddedField
  exact compact_model_field_measurable (currentTail_modelField_smooth (by positivity) haR
    (by positivity) hβ.le hβ' (by norm_num) (by norm_num))

theorem currentTailOracle_exact {d : ℕ} (hd : 1 ≤ d) {δ R β t : ℝ}
    (hδ : 0 < δ) (haR : Real.sqrt δ/4 < R) (hβ : 0 < β) (hβ' : β ≤ 1/4)
    (ht : 0 < t) (x : Euc d) :
    currentTailOracle hd δ R β t x=exactScore (currentTailPrior hd δ R β 1) t x := by
  let μ := currentTailScalarLaw (Real.sqrt δ/4) R (Real.sqrt δ/8) β 1
  let := isProbabilityMeasure_currentTailScalarLaw (a := Real.sqrt δ/4) (ell := Real.sqrt δ/8) (w := 1)
    (by positivity) haR (by positivity) hβ.le hβ' (by norm_num) (by norm_num)
  have hD := currentTail_heat_differentiable (a := Real.sqrt δ/4) (ell := Real.sqrt δ/8)
    (by positivity) haR (by positivity) hβ.le hβ' (by norm_num : (1:ℝ) ≤ 1) (by norm_num) ht
  have hP := currentTail_heat_positive (a := Real.sqrt δ/4) (ell := Real.sqrt δ/8)
    (by positivity) haR (by positivity) hβ.le hβ' (by norm_num : (1:ℝ) ≤ 1) (by norm_num) ht
  exact (compact_padded_model_score hd μ 1 ht (currentTailScalarLaw_ae_mem_nonneg
    (show 0 ≤ Real.sqrt δ/4 by positivity)) hD hP x).symm

theorem currentTailOracle_common_energy {d : ℕ} (hd : 1 ≤ d) {δ R β t h : ℝ}
    (hδ : 0 < δ) (haR : Real.sqrt δ/4 < R) (hβ : 0 < β) (hβ' : β ≤ 1/4)
    (ht : 0 < t) (hh : 0 ≤ h) (hh' : h ≤ 1) :
    ENNReal.ofReal t*(∫⁻ x, ENNReal.ofReal
      (‖currentTailOracle hd δ R β t x-exactScore (currentTailPrior hd δ R β (1+h)) t x‖^2)
      ∂smoothed (currentTailPrior hd δ R β (1+h)) t) ≤
      ENNReal.ofReal (5*h^2*(β/Real.log (R/(Real.sqrt δ/4)))) := by
  let Q := currentTailScalarLaw (Real.sqrt δ/4) R (Real.sqrt δ/8) β (1+h)
  let := isProbabilityMeasure_currentTailScalarLaw (a := Real.sqrt δ/4) (ell := Real.sqrt δ/8)
    (by positivity) haR (by positivity) hβ.le hβ' (show 1 ≤ 1+h by linarith) (show 1+h ≤ 2 by linarith)
  let := compactModelPrior_probability Q 1
  have hQ : MemLp id 2 (compactModelPrior Q 1) := compact_model_memLp Q 1
    (currentTailScalarLaw_ae_mem_nonneg (show 0 ≤ Real.sqrt δ/4 by positivity))
  rw [currentTailOracle,currentTailPrior,Dense.embeddedField_energy_identity hd zero_lt_one ht _ hQ _
    (compact_model_field_measurable (currentTail_modelField_smooth (by positivity) haR
      (by positivity) hβ.le hβ' (by norm_num) (by norm_num)))]
  simpa only [Dense.localVariance,one_pow,div_one] using
    tail_model_common_energy (by positivity : 0 < Real.sqrt δ/4) haR
      (by positivity : 0 < Real.sqrt δ/8) (by nlinarith [Real.sqrt_nonneg δ] : Real.sqrt δ/8 ≤ Real.sqrt δ/4)
      hβ hβ' ht hh hh'

end DiffusionLower.CurrentManuscript
