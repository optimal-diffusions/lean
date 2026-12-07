import SqrtDiffusion.Channel.GaussianAffinityGeometry
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma gaussian_affinity_integral_bound (a b d : E) {r : ℝ} (hr : 0 ≤ r)
    (ha : ‖a‖ ≤ 2*r) (hb : ‖b‖ ≤ 2*r) :
    (∫ h, Real.exp (-‖d‖^2/8 + (3/64:ℝ)*‖d‖^2 +
      inner ℝ d ((1/4:ℝ)•(a-b)) + (‖a‖^2+‖b‖^2)/4 + r^2/2 +
      inner ℝ ((1/2:ℝ)•(a+b)) h + (1/32:ℝ)*|inner ℝ d h|) ∂stdGaussian E) ≤
      2*Real.exp (15*r^2) := by
  let K := -‖d‖^2/8 + (3/64:ℝ)*‖d‖^2 + inner ℝ d ((1/4:ℝ)•(a-b)) +
    (‖a‖^2+‖b‖^2)/4 + r^2/2
  let k := (1/2:ℝ)•(a+b)
  have he (s : ℝ) (hs : |s| ≤ 1/32) :
      Real.exp K * Real.exp (‖k+s•d‖^2/2) ≤ Real.exp (15*r^2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (gaussian_affinity_remainder_bound a b d hr ha hb s hs)
  have hg := integral_stdGaussian_exp_inner_abs_le k d (1/32)
  have hp := he (1/32) (by norm_num)
  have hn := he (-1/32) (by norm_num)
  have hd : (-1/32:ℝ) • d = -((1/32:ℝ)•d) := by module
  rw [hd] at hn
  change (∫ h, Real.exp (K + inner ℝ k h + (1/32:ℝ)*|inner ℝ d h|) ∂stdGaussian E) ≤ _
  simp_rw [add_assoc K, Real.exp_add K]
  rw [integral_const_mul]
  have hm := mul_le_mul_of_nonneg_left hg (Real.exp_pos K).le
  rw [mul_add] at hm
  simp only [sub_eq_add_neg] at hm
  linarith
lemma integrable_gaussian_affinity_majorant (a b d : E) (r : ℝ) :
    Integrable (fun h => Real.exp (-‖d‖^2/8 + (3/64:ℝ)*‖d‖^2 +
      inner ℝ d ((1/4:ℝ)•(a-b)) + (‖a‖^2+‖b‖^2)/4 + r^2/2 +
      inner ℝ ((1/2:ℝ)•(a+b)) h + (1/32:ℝ)*|inner ℝ d h|)) (stdGaussian E) := by
  let K := -‖d‖^2/8 + (3/64:ℝ)*‖d‖^2 + inner ℝ d ((1/4:ℝ)•(a-b)) +
    (‖a‖^2+‖b‖^2)/4 + r^2/2
  change Integrable (fun h => Real.exp (K+inner ℝ ((1/2:ℝ)•(a+b)) h+(1/32:ℝ)*|inner ℝ d h|)) _
  simp_rw [add_assoc K, Real.exp_add K]
  exact (integrable_stdGaussian_exp_inner_abs ((1/2:ℝ)•(a+b)) d (1/32)).const_mul _
lemma gaussian_copy_abs_exponent_le (h d : E) :
    (1/32:ℝ)*(‖d‖^2+|inner ℝ h d+‖d‖^2/2|) ≤
      (3/64:ℝ)*‖d‖^2+(1/32:ℝ)*|inner ℝ d h| := by
  have he := abs_add_le (inner ℝ h d) (‖d‖^2/2)
  rw [abs_of_nonneg (by positivity : 0 ≤ ‖d‖^2/2)] at he
  rw [real_inner_comm h d]
  linarith
end SqrtDiffusion.Channel
