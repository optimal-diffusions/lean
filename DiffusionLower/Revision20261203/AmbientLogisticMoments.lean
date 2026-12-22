import DiffusionLower.Revision20261203.AmbientLogistic
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Exponential tails, actual moments, and boundary limits of the
manuscript logistic kernel. -/

open MeasureTheory Filter Set Real
open scoped Topology

namespace DiffusionLower.Revision20261203

theorem ambient_logistic_even {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ambientLogistic s (-x) = ambientLogistic s x := by
  unfold ambientLogistic
  rw [neg_neg, show x/s = -(-x/s) by ring, exp_neg]
  have h0 := exp_pos (-x/s)
  have ha : 0 < 1 + exp (-x/s) := by positivity
  have hib : 0 < 1 + (exp (-x/s))⁻¹ := by positivity
  field_simp [hs.ne',h0.ne',ha.ne',hib.ne']
  ring

theorem ambient_logistic_exp_envelope {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ambientLogistic s x ≤ exp (-|x|/s)/s := by
  have h (y : ℝ) (hy : 0 ≤ y) : ambientLogistic s y ≤ exp (-y/s)/s := by
    unfold ambientLogistic
    apply div_le_div_of_nonneg_left (exp_pos _).le hs
    have H : 1 ≤ (1+exp (-y/s))^2 := by nlinarith [exp_pos (-y/s)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left H hs.le
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact h x hx
  · rw [abs_of_nonpos hx, ← ambient_logistic_even hs x]
    exact h (-x) (neg_nonneg.mpr hx)

private theorem ambient_abs_exp_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => exp (-b*|x|)) := by
  let f := fun x : ℝ => exp (-b*|x|)
  have hR : IntegrableOn f (Ioi 0) := by
    apply (exp_neg_integrableOn_Ioi 0 hb).congr_fun
    · intro x hx
      change _ = exp (-b*|x|)
      rw [abs_of_nonneg hx.le]
    · exact measurableSet_Ioi
  have hP := MeasurePreserving.integrableOn_comp_preimage
    (Measure.measurePreserving_neg (volume : Measure ℝ))
    (Homeomorph.neg ℝ).measurableEmbedding (f := f) (s := Iio (0:ℝ))
  have he : Neg.neg ⁻¹' Iio (0:ℝ) = Ioi (0:ℝ) := by
    ext x
    change -x < 0 ↔ 0 < x
    exact neg_lt_zero
  have hL : IntegrableOn f (Iio (0:ℝ)) := hP.mp
    (by simpa only [Function.comp_def, he, f, abs_neg] using hR)
  have hL' := (integrableOn_Iic_iff_integrableOn_Iio (f := f) (b := (0:ℝ))).2 hL
  simpa only [Iic_union_Ioi, integrableOn_univ] using hL'.union hR

theorem ambient_logistic_polynomial_envelope {s : ℝ} (hs : 0 < s) (n : ℕ) (x : ℝ) :
    |x|^n*ambientLogistic s x ≤
      ((2*s)^n*(n.factorial:ℝ)/s)*exp (-(1/(2*s))*|x|) := by
  let u := |x|/(2*s)
  have hu : 0 ≤ u := by unfold u; positivity
  have hA := (div_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))).1
    (pow_div_factorial_le_exp u hu n)
  have hx : |x| = (2*s)*u := by unfold u; field_simp [hs.ne']
  have he : -|x|/s = -u + -u := by unfold u; ring
  have he' : -(1/(2*s))*|x| = -u := by unfold u; ring
  calc
    _ ≤ |x|^n*(exp (-|x|/s)/s) := mul_le_mul_of_nonneg_left
      (ambient_logistic_exp_envelope hs x) (pow_nonneg (abs_nonneg _) _)
    _ = ((2*s)^n/s) * (u^n*exp (-u))*exp (-u) := by
      rw [he, exp_add]
      conv_lhs => rw [hx,mul_pow]
      ring
    _ ≤ (2*s)^n/s*((n.factorial:ℝ))*exp (-u) := by
      have hM := (mul_le_mul_of_nonneg_right hA (exp_pos (-u)).le)
      rw [mul_right_comm (exp u), ← exp_add, add_neg_cancel, exp_zero, one_mul] at hM
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM (by positivity)) (exp_pos _).le
    _ = _ := by rw [he']; ring

theorem ambient_logistic_moment_integrable {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Integrable (fun x => |x|^n*ambientLogistic s x) := by
  have hI := ambient_abs_exp_integrable (show 0 < 1/(2*s) by positivity)
  apply (hI.const_mul ((2*s)^n*(n.factorial:ℝ)/s)).mono_nonneg
  · have hC : Continuous (ambientLogistic s) := continuous_iff_continuousAt.2
      (fun x => (ambient_logistic_derivative hs x).continuousAt)
    exact ((continuous_abs.pow n).mul hC).aestronglyMeasurable
  · exact Eventually.of_forall (fun x =>
      mul_nonneg (pow_nonneg (abs_nonneg _) _) (ambient_logistic_pos hs x).le)
  · exact Eventually.of_forall (ambient_logistic_polynomial_envelope hs n)

end DiffusionLower.Revision20261203
