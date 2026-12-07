import SqrtDiffusion.Channel.GaussianLinearMGF
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma gaussian_affinity_exponent (h d a b : E) :
    -‖h+(1/2:ℝ)•d‖^2/2 - ‖h-(1/2:ℝ)•d‖^2/2 +
      ‖h+(1/2:ℝ)•d+a‖^2/4 + ‖h-(1/2:ℝ)•d+b‖^2/4 =
    -‖h‖^2/2-‖d‖^2/8 + inner ℝ h ((1/2:ℝ)•(a+b)) +
      inner ℝ d ((1/4:ℝ)•(a-b)) + (‖a‖^2+‖b‖^2)/4 := by
  simp only [norm_add_sq_real, norm_sub_sq_real, inner_add_left, inner_sub_left,
    inner_smul_left, inner_add_right, inner_sub_right, inner_smul_right,
    conj_trivial, norm_smul, Real.norm_eq_abs]
  norm_num
  ring
lemma gaussian_affinity_remainder_bound (a b d : E) {r : ℝ} (hr : 0 ≤ r)
    (ha : ‖a‖ ≤ 2*r) (hb : ‖b‖ ≤ 2*r) (s : ℝ) (hs : |s| ≤ 1/32) :
    -‖d‖^2/8 + (3/64:ℝ)*‖d‖^2 + inner ℝ d ((1/4:ℝ)•(a-b)) +
      (‖a‖^2+‖b‖^2)/4 + r^2/2 + ‖(1/2:ℝ)•(a+b)+s•d‖^2/2 ≤ 15*r^2 := by
  have hk : ‖(1/2:ℝ)•(a+b)‖ ≤ 2*r := by
    rw [norm_smul, Real.norm_eq_abs]
    norm_num
    linarith [norm_add_le a b]
  have hl : ‖(1/4:ℝ)•(a-b)‖ ≤ r := by
    rw [norm_smul, Real.norm_eq_abs]
    norm_num
    linarith [norm_sub_le a b]
  have hs' : ‖s•d‖ ≤ (1/32:ℝ)*‖d‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)
  have hadd := norm_add_le ((1/2:ℝ)•(a+b)) (s•d)
  have hinner := real_inner_le_norm d ((1/4:ℝ)•(a-b))
  have hprod : ‖d‖ * ‖(1/4:ℝ)•(a-b)‖ ≤ ‖d‖*r :=
    mul_le_mul_of_nonneg_left hl (norm_nonneg _)
  have ha2 := (sq_le_sq₀ (norm_nonneg a) (by positivity)).mpr ha
  have hb2 := (sq_le_sq₀ (norm_nonneg b) (by positivity)).mpr hb
  have hk2 := (sq_le_sq₀ (norm_nonneg ((1/2:ℝ)•(a+b))) (by positivity)).mpr hk
  have hs2 := (sq_le_sq₀ (norm_nonneg (s•d)) (by positivity)).mpr hs'
  have hadd2 := (sq_le_sq₀ (norm_nonneg ((1/2:ℝ)•(a+b)+s•d)) (by positivity)).mpr hadd
  have hdiff := sq_nonneg (‖(1/2:ℝ)•(a+b)‖-‖s•d‖)
  nlinarith [sq_nonneg (‖d‖/4-4*r)]
end SqrtDiffusion.Channel
