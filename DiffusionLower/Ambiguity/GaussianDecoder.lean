import DiffusionLower.Model.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Gaussian noise facts for the terminal decoder

The source uses the original pair radius `sqrt δ`; no enlargement of that
radius is used. The central-mass estimate below gives an explicit strictly
positive lower bound for the source's decoder correlation constant.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DiffusionLower.Ambiguity

/-- Every coordinate of the actual multivariate standard Gaussian has the
one-dimensional standard Gaussian law. -/
theorem stdGaussian_map_coordinate {d : ℕ} (i : Fin d) :
    (stdGaussian (Euc d)).map (fun g => g i) = gaussianReal 0 1 := by
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  exact (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i).map_eq

/-- A polynomial lower bound with a rational central mass margin. -/
theorem gaussian_central_integral_lower :
    (5 / 8 : ℝ) ≤ ∫ x in (-1 : ℝ)..1, gaussianPDFReal 0 1 x := by
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hcs : (3 / 8 : ℝ) ≤ c := by
    have hs : Real.sqrt (2 * Real.pi) < (8 / 3 : ℝ) := by
      have hsq := Real.sq_sqrt (show 0 ≤ 2 * Real.pi by positivity)
      have h0 := Real.sqrt_nonneg (2 * Real.pi)
      have hp := Real.pi_lt_d2
      nlinarith
    dsimp [c]
    rw [← one_div]
    apply (le_div_iff₀ (by positivity)).2
    linarith
  have hf : IntervalIntegrable (fun x : ℝ => c * (1 - x ^ 2 / 2)) volume (-1) 1 :=
    (by fun_prop : Continuous (fun x : ℝ => c * (1 - x ^ 2 / 2))).intervalIntegrable _ _
  have hg : IntervalIntegrable (gaussianPDFReal 0 1) volume (-1) 1 :=
    (integrable_gaussianPDFReal _ _).intervalIntegrable
  have hm : (∫ x in (-1 : ℝ)..1, c * (1 - x ^ 2 / 2)) ≤
      ∫ x in (-1 : ℝ)..1, gaussianPDFReal 0 1 x := by
    apply intervalIntegral.integral_mono_on (by norm_num) hf hg
    intro x _
    have he := Real.add_one_le_exp (-(x ^ 2) / 2)
    have h := mul_le_mul_of_nonneg_left he hc.le
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, c]
    dsimp [c] at h
    nlinarith [h]
  have hi : (∫ x in (-1 : ℝ)..1, c * (1 - x ^ 2 / 2)) = c * (5 / 3) := by
    have hf2 : IntervalIntegrable (fun x : ℝ => x ^ 2 / 2) volume (-1) 1 :=
      (show Continuous (fun x : ℝ => x ^ 2 / 2) by fun_prop).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      intervalIntegrable_const hf2, intervalIntegral.integral_div,
      intervalIntegral.integral_const, integral_pow]
    norm_num
  rw [hi] at hm
  nlinarith

/-- The actual Gaussian mass of the decoder's correctness interval is bounded
away from one half. -/
theorem gaussian_central_mass_lower :
    (5 / 8 : ℝ) ≤ (gaussianReal 0 1).real (Set.Ioo (-1) 1) := by
  rw [measureReal_def, gaussianReal_apply_eq_integral _ (by norm_num),
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
  exact gaussian_central_integral_lower

/-- The source correlation constant `2 P(|G|<1)-1` is strictly positive. -/
theorem gaussian_decoder_correlation_pos :
    0 < 2 * (gaussianReal 0 1).real (Set.Ioo (-1) 1) - 1 := by
  linarith [gaussian_central_mass_lower]

/-- The sharp elementary one-sided standard Gaussian Chernoff bound. -/
theorem gaussian_upper_tail_le {r : ℝ} (hr : 0 ≤ r) :
    (gaussianReal 0 1).real {x | r ≤ x} ≤ Real.exp (-(r ^ 2) / 2) := by
  have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) r hr
    (integrable_exp_mul_gaussianReal r)
  rw [mgf_id_gaussianReal] at h
  simp only [id_eq, zero_mul, NNReal.coe_one, one_mul, zero_add, ← Real.exp_add] at h
  convert h using 1
  congr 1
  ring

/-- The corresponding lower-tail bound. -/
theorem gaussian_lower_tail_le {r : ℝ} (hr : 0 ≤ r) :
    (gaussianReal 0 1).real {x | x ≤ -r} ≤ Real.exp (-(r ^ 2) / 2) := by
  have h := measure_le_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) (-r)
    (neg_nonpos.mpr hr) (integrable_exp_mul_gaussianReal (-r))
  rw [mgf_id_gaussianReal] at h
  simp only [id_eq, zero_mul, NNReal.coe_one, one_mul, zero_add, ← Real.exp_add] at h
  convert h using 1
  congr 1
  ring

/-- A two-sided tail for the within-pair and label decoders. -/
theorem gaussian_abs_tail_le {r : ℝ} (hr : 0 ≤ r) :
    (gaussianReal 0 1).real {x | r ≤ |x|} ≤ 2 * Real.exp (-(r ^ 2) / 2) := by
  have heq : {x : ℝ | r ≤ |x|} = {x | r ≤ x} ∪ {x | x ≤ -r} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
  rw [heq]
  exact (measureReal_union_le _ _).trans (by linarith [gaussian_upper_tail_le hr, gaussian_lower_tail_le hr])

end DiffusionLower.Ambiguity
