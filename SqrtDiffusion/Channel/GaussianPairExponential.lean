import SqrtDiffusion.Channel.GaussianNormSquareMGF
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma gaussian_pair_quadratic_le (x y : E) :
    ‖x-y‖^2 + |inner ℝ x (x-y)| ≤ 4*(‖x‖^2+‖y‖^2) := by
  have hn := norm_sub_le x y
  have hi := abs_real_inner_le_norm x (x-y)
  have hm := mul_le_mul_of_nonneg_left hn (norm_nonneg x)
  have hs : ‖x-y‖^2 ≤ (‖x‖+‖y‖)^2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hn
  nlinarith [sq_nonneg (‖x‖-‖y‖), sq_nonneg ‖x‖, sq_nonneg ‖y‖]
lemma exp_add_le_half_exp_double (a b : ℝ) :
    Real.exp (a+b) ≤ (Real.exp (2*a)+Real.exp (2*b))/2 := by
  rw [Real.exp_add, show 2*a=a+a by ring, show 2*b=b+b by ring, Real.exp_add, Real.exp_add]
  nlinarith [sq_nonneg (Real.exp a-Real.exp b)]
lemma gaussian_pair_exponential_le (x y : E) :
    Real.exp ((1/32:ℝ)*(‖x-y‖^2+|inner ℝ x (x-y)|)) ≤
      (Real.exp ((1/4:ℝ)*‖x‖^2)+Real.exp ((1/4:ℝ)*‖y‖^2))/2 := by
  have hh := gaussian_pair_quadratic_le x y
  have he := exp_add_le_half_exp_double ((1/8:ℝ)*‖x‖^2) ((1/8:ℝ)*‖y‖^2)
  norm_num only [← mul_assoc, show (2:ℝ)*(1/8)=1/4 by norm_num] at he
  have hb : (1/32:ℝ)*(‖x-y‖^2+|inner ℝ x (x-y)|) ≤ (1/8:ℝ)*‖x‖^2+(1/8:ℝ)*‖y‖^2 := by linarith
  exact (Real.exp_le_exp.mpr hb).trans he
lemma gaussian_pair_exp_integrable_and_bound {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (G H : Ω → E) (hG : Measurable G) (hH : Measurable H)
    (hGmap : ν.map G = stdGaussian E) (hHmap : ν.map H = stdGaussian E) :
    Integrable (fun ω => Real.exp ((1/32:ℝ)*(‖G ω-H ω‖^2+|inner ℝ (G ω) (G ω-H ω)|))) ν ∧
      (∫ ω, Real.exp ((1/32:ℝ)*(‖G ω-H ω‖^2+|inner ℝ (G ω) (G ω-H ω)|)) ∂ν) ≤
        Real.exp ((Fintype.card ι : ℝ)/2) := by
  have get (F : Ω → E) (hF : Measurable F) (hmap : ν.map F = stdGaussian E) :
      Integrable (fun ω => Real.exp ((1/4:ℝ)*‖F ω‖^2)) ν ∧
        (∫ ω, Real.exp ((1/4:ℝ)*‖F ω‖^2) ∂ν) ≤ Real.exp ((Fintype.card ι : ℝ)/2) := by
    have hi := integrable_stdGaussian_exp_norm_sq (ι := ι) (1/4) (by norm_num)
    have hb := integral_stdGaussian_exp_small_norm_sq_le (ι := ι) (1/4) le_rfl
    rw [← hmap] at hi hb
    rw [integral_map hF.aemeasurable (by fun_prop)] at hb
    exact ⟨(integrable_map_measure (by fun_prop) hF.aemeasurable).mp hi, hb⟩
  obtain ⟨hiG,hbG⟩ := get G hG hGmap
  obtain ⟨hiH,hbH⟩ := get H hH hHmap
  have hi : Integrable (fun ω => (Real.exp ((1/4:ℝ)*‖G ω‖^2)+Real.exp ((1/4:ℝ)*‖H ω‖^2))/2) ν :=
    (hiG.add hiH).div_const 2
  have ht : Integrable (fun ω => Real.exp ((1/32:ℝ)*(‖G ω-H ω‖^2+|inner ℝ (G ω) (G ω-H ω)|))) ν := by
    apply hi.mono' (by fun_prop)
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact gaussian_pair_exponential_le (G ω) (H ω)
  refine ⟨ht, (integral_mono ht hi (fun ω => gaussian_pair_exponential_le (G ω) (H ω))).trans ?_⟩
  rw [integral_div, integral_add hiG hiH]
  linarith
end SqrtDiffusion.Channel
