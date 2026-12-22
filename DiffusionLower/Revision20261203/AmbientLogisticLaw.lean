import DiffusionLower.Revision20261203.AmbientLogisticMoments
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The real probability law and the tails needed to justify the actual
logistic × Gaussian posterior integration by parts. -/

open MeasureTheory Filter Real Set
open scoped ENNReal Topology

namespace DiffusionLower.Revision20261203

noncomputable def ambientLogisticLaw (s : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (ambientLogistic s x))

theorem ambient_logistic_continuous {s : ℝ} (hs : 0 < s) : Continuous (ambientLogistic s) :=
  continuous_iff_continuousAt.2 (fun x => (ambient_logistic_derivative hs x).continuousAt)

theorem ambient_logistic_probability {s : ℝ} (hs : 0 < s) :
    IsProbabilityMeasure (ambientLogisticLaw s) := by
  obtain ⟨hi,hI⟩ := ambient_logistic_normalized hs
  refine ⟨?_⟩
  rw [ambientLogisticLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun x =>
      (ambient_logistic_pos hs x).le)), hI, ENNReal.ofReal_one]

theorem ambient_logistic_integrable_iff {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) :
    Integrable f (ambientLogisticLaw s) ↔ Integrable (fun y => ambientLogistic s y*f y) := by
  unfold ambientLogisticLaw
  rw [integrable_withDensity_iff_integrable_smul'
    (ambient_logistic_continuous hs).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [smul_eq_mul, ENNReal.toReal_ofReal (ambient_logistic_pos hs _).le]

theorem ambient_logistic_integral {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) :
    (∫ y, f y ∂ambientLogisticLaw s) = ∫ y, ambientLogistic s y*f y := by
  unfold ambientLogisticLaw
  rw [integral_withDensity_eq_integral_toReal_smul
    (ambient_logistic_continuous hs).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [smul_eq_mul, ENNReal.toReal_ofReal (ambient_logistic_pos hs _).le]

theorem ambient_logistic_L1_L2 {s : ℝ} (hs : 0 < s) :
    Integrable id (ambientLogisticLaw s) ∧ Integrable (fun y => y^2) (ambientLogisticLaw s) := by
  refine ⟨(ambient_logistic_integrable_iff hs id).2 ?_,
    (ambient_logistic_integrable_iff hs _).2 ?_⟩
  · apply (ambient_logistic_moment_integrable hs 1).mono
    · exact ((ambient_logistic_continuous hs).mul continuous_id).aestronglyMeasurable
    · exact Eventually.of_forall (fun y => by
        simp only [id_eq, pow_one, norm_mul, Real.norm_eq_abs,
          abs_of_pos (ambient_logistic_pos hs y), abs_abs]
        rw [mul_comm (ambientLogistic s y)])
  · simpa only [sq_abs, mul_comm] using ambient_logistic_moment_integrable hs 2

theorem ambient_logistic_affine_boundary {s Z m : ℝ} (hs : 0 < s) (hZ : 0 < Z)
    {w : ℝ → ℝ} (hw : ∀ y, 0 ≤ w y ∧ w y ≤ 1)
    {l : Filter ℝ} (hAbs : Tendsto (fun y : ℝ => |y|) l atTop) :
    Tendsto (fun y => (y-m)*(ambientLogistic s y*w y/Z)) l (𝓝 0) := by
  let a := fun y => exp (-(1/(2*s))*|y|)
  let C := ((2*s)/s+|m|/s)/Z
  have ha : Tendsto a l (𝓝 0) := by
    have hc : -(1/(2*s)) < 0 := neg_neg_of_pos (by positivity)
    exact tendsto_exp_atBot.comp (hAbs.const_mul_atTop_of_neg hc)
  have hC : Tendsto (fun y => C*a y) l (𝓝 0) := by simpa only [mul_zero] using ha.const_mul C
  apply tendsto_iff_dist_tendsto_zero.2
  refine squeeze_zero (fun _ => dist_nonneg) ?_ hC
  intro y
  rw [Real.dist_eq, sub_zero, abs_mul, abs_div,
    abs_of_pos hZ, abs_of_nonneg (mul_nonneg (ambient_logistic_pos hs y).le (hw y).1),
    ← mul_div_assoc]
  have hG : |y-m| ≤ |y|+|m| := abs_sub _ _
  have h0 := ambient_logistic_polynomial_envelope hs 0 y
  have h1 := ambient_logistic_polynomial_envelope hs 1 y
  change _ ≤ (((2*s)/s+|m|/s)/Z)*a y
  exact calc
    _ ≤ ((|y|+|m|)*(ambientLogistic s y*1))/Z :=
      div_le_div_of_nonneg_right (mul_le_mul hG
        (mul_le_mul_of_nonneg_left (hw y).2 (ambient_logistic_pos hs y).le)
        (mul_nonneg (ambient_logistic_pos hs y).le (hw y).1) (by positivity)) hZ.le
    _ = ((|y| * ambientLogistic s y)+|m| * ambientLogistic s y)/Z := by ring
    _ ≤ (((2*s)/s)*a y+|m| * ((1/s)*a y))/Z := by
      apply div_le_div_of_nonneg_right (add_le_add _ (mul_le_mul_of_nonneg_left _ (abs_nonneg _))) hZ.le
      · simpa only [a,pow_one,Nat.factorial_one,Nat.cast_one,mul_one] using h1
      · simpa only [a,pow_zero,Nat.factorial_zero,Nat.cast_one,one_mul] using h0
    _ = _ := by ring

end DiffusionLower.Revision20261203
