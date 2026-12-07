import SqrtDiffusion.Channel.GaussianDensity
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma stdGaussian_map_inner (v : E) :
    (stdGaussian E).map (innerSL ℝ v) = gaussianReal 0 (‖v‖^2).toNNReal := by
  rw [IsGaussian.map_eq_gaussianReal, variance_dual_stdGaussian, innerSL_apply_norm]
  congr 1
  exact integral_strongDual_stdGaussian _
lemma integrable_stdGaussian_exp_inner (v : E) (s : ℝ) :
    Integrable (fun g => Real.exp (s * inner ℝ v g)) (stdGaussian E) := by
  have h := integrable_exp_mul_gaussianReal (μ := 0) (v := (‖v‖^2).toNNReal) s
  rw [← stdGaussian_map_inner v] at h
  exact (integrable_map_measure (μ := stdGaussian E) (f := innerSL ℝ v) (g := fun y : ℝ => Real.exp (s*y))
    (by fun_prop) (by fun_prop)).mp h
lemma integral_stdGaussian_exp_inner (v : E) (s : ℝ) :
    (∫ g, Real.exp (s * inner ℝ v g) ∂stdGaussian E) = Real.exp (s^2 * ‖v‖^2 / 2) := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := (‖v‖^2).toNNReal)) s
  change (∫ x, Real.exp (s*x) ∂gaussianReal 0 (‖v‖^2).toNNReal) = _ at h
  rw [← stdGaussian_map_inner v, integral_map (by fun_prop) (by fun_prop)] at h
  simpa only [innerSL_apply_apply, Real.coe_toNNReal _ (sq_nonneg _), zero_mul, mul_zero, zero_add, mul_comm] using h
lemma exp_add_abs_le (a b c : ℝ) :
    Real.exp (a+c*|b|) ≤ Real.exp (a+c*b)+Real.exp (a-c*b) := by
  rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg hb]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hb]
    have he : a+c*(-b)=a-c*b := by ring
    rw [he]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
lemma integrable_stdGaussian_exp_inner_abs (k v : E) (c : ℝ) :
    Integrable (fun g => Real.exp (inner ℝ k g+c*|inner ℝ v g|)) (stdGaussian E) := by
  have hp := integrable_stdGaussian_exp_inner (k+c•v) 1
  have hn := integrable_stdGaussian_exp_inner (k-c•v) 1
  apply (hp.add hn).mono' (by fun_prop)
  filter_upwards [] with g
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  simpa only [one_mul, Pi.add_apply, inner_add_left, inner_sub_left, inner_smul_left, conj_trivial, smul_eq_mul] using
    exp_add_abs_le (inner ℝ k g) (inner ℝ v g) c
lemma integral_stdGaussian_exp_inner_abs_le (k v : E) (c : ℝ) :
    (∫ g, Real.exp (inner ℝ k g+c*|inner ℝ v g|) ∂stdGaussian E) ≤
      Real.exp (‖k+c•v‖^2/2)+Real.exp (‖k-c•v‖^2/2) := by
  have hp := integrable_stdGaussian_exp_inner (k+c•v) 1
  have hn := integrable_stdGaussian_exp_inner (k-c•v) 1
  calc
    _ ≤ ∫ g, Real.exp (1*inner ℝ (k+c•v) g)+Real.exp (1*inner ℝ (k-c•v) g) ∂stdGaussian E := by
      apply integral_mono (integrable_stdGaussian_exp_inner_abs k v c) (hp.add hn)
      intro g
      simpa only [one_mul, Pi.add_apply, inner_add_left, inner_sub_left, inner_smul_left, conj_trivial, smul_eq_mul] using
        exp_add_abs_le (inner ℝ k g) (inner ℝ v g) c
    _ = _ := by
      rw [integral_add hp hn, integral_stdGaussian_exp_inner, integral_stdGaussian_exp_inner]
      norm_num
end SqrtDiffusion.Channel
