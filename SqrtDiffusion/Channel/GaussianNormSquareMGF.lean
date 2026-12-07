import SqrtDiffusion.Channel.Posterior
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma integrable_exp_neg_norm_sq (b : ℝ) (hb : 0 < b) :
    Integrable (fun x : E => Real.exp (-b*‖x‖^2)) := by
  have hi := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (show 0 < (b : ℂ).re from hb) (0 : ℂ) (0 : E)
  convert hi.re using 1
  ext x
  simp only [zero_mul, add_zero]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  rfl
lemma stdGaussian_integrable_iff_density (f : E → ℝ) :
    Integrable f (stdGaussian E) ↔ Integrable (fun x =>
      gaussianConstant ι * Real.exp (-‖x‖^2/2) * f x) := by
  rw [stdGaussian_eq_withDensity]
  change Integrable f ((volume : Measure E).withDensity (fun x => ENNReal.ofReal (gaussianConstant ι * Real.exp (-‖x‖^2/2)))) ↔ _
  simpa only [ENNReal.toReal_ofReal (mul_nonneg (gaussianConstant_pos (ι := ι)).le
    (Real.exp_pos _).le), smul_eq_mul] using
    (integrable_withDensity_iff_integrable_smul' (μ := (volume : Measure E)) (f := fun x : E => ENNReal.ofReal (gaussianConstant ι * Real.exp (-‖x‖^2/2))) (by unfold gaussianConstant; fun_prop)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) (g := f))
lemma integrable_stdGaussian_exp_norm_sq (t : ℝ) (ht : t < 1/2) :
    Integrable (fun x : E => Real.exp (t*‖x‖^2)) (stdGaussian E) := by
  rw [stdGaussian_integrable_iff_density]
  have hi := (integrable_exp_neg_norm_sq (ι := ι) (1/2-t) (by linarith)).const_mul (gaussianConstant ι)
  convert hi using 1
  ext x
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring
lemma integral_stdGaussian_density (f : E → ℝ) :
    (∫ x, f x ∂stdGaussian E) = ∫ x, gaussianConstant ι * Real.exp (-‖x‖^2/2) * f x := by
  rw [stdGaussian_eq_withDensity, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  rfl
lemma integral_stdGaussian_exp_norm_sq_raw (t : ℝ) (ht : t < 1/2) :
    (∫ x : E, Real.exp (t*‖x‖^2) ∂stdGaussian E) =
      gaussianConstant ι * (Real.pi/(1/2-t)) ^ ((Fintype.card ι : ℝ)/2) := by
  rw [integral_stdGaussian_density]
  have he (x : E) : gaussianConstant ι * Real.exp (-‖x‖^2/2) * Real.exp (t*‖x‖^2) =
      gaussianConstant ι * Real.exp (-(1/2-t)*‖x‖^2) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by linarith)]
  congr 2
  simp
lemma integral_stdGaussian_exp_norm_sq (t : ℝ) (ht : t < 1/2) :
    (∫ x : E, Real.exp (t*‖x‖^2) ∂stdGaussian E) =
      (1-2*t) ^ (-(Fintype.card ι : ℝ)/2) := by
  have h0 := integral_stdGaussian_exp_norm_sq_raw (ι := ι) 0 (by norm_num)
  simp only [zero_mul, Real.exp_zero, integral_const, probReal_univ, one_smul, sub_zero] at h0
  have ht' : 0 < 1-2*t := by linarith
  have ht'' : 1/2-t ≠ 0 := by linarith
  rw [integral_stdGaussian_exp_norm_sq_raw t ht]
  have he : Real.pi/(1/2-t) = (Real.pi/(1/2))*((1-2*t)⁻¹) := by
    field_simp [ht'.ne', ht'']
  rw [he, Real.mul_rpow (by positivity) (by positivity), ← mul_assoc, ← h0, one_mul]
  rw [Real.inv_rpow ht'.le, ← Real.rpow_neg ht'.le]
  congr 1
  ring
lemma integral_stdGaussian_exp_quarter_norm_sq :
    (∫ x : E, Real.exp ((1/4:ℝ)*‖x‖^2) ∂stdGaussian E) =
      (2 : ℝ)^((Fintype.card ι : ℝ)/2) := by
  rw [integral_stdGaussian_exp_norm_sq _ (by norm_num)]
  norm_num only [show (1-2*(1/4:ℝ)) = 1/2 by norm_num]
  rw [neg_div, Real.rpow_neg_eq_inv_rpow]
  norm_num
lemma integral_stdGaussian_exp_small_norm_sq_le (t : ℝ) (ht : t ≤ 1/4) :
    (∫ x : E, Real.exp (t*‖x‖^2) ∂stdGaussian E) ≤ Real.exp ((Fintype.card ι : ℝ)/2) := by
  have hm : (∫ x : E, Real.exp (t*‖x‖^2) ∂stdGaussian E) ≤
      ∫ x : E, Real.exp ((1/4:ℝ)*‖x‖^2) ∂stdGaussian E := by
    apply integral_mono (integrable_stdGaussian_exp_norm_sq t (by linarith))
      (integrable_stdGaussian_exp_norm_sq (1/4) (by norm_num))
    intro x
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht (sq_nonneg _))
  rw [integral_stdGaussian_exp_quarter_norm_sq] at hm
  refine hm.trans ?_
  rw [Real.rpow_def_of_pos (by norm_num)]
  apply Real.exp_le_exp.mpr
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hd : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  nlinarith
end SqrtDiffusion.Channel
