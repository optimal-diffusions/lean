import SqrtDiffusion.Channel.GaussianCell
open MeasureTheory
namespace SqrtDiffusion.Channel
lemma integrable_of_integrable_exp_div {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    {C : ℝ} (hC : 0 < C) (he : Integrable (fun x => Real.exp (f x/C)) μ) : Integrable f μ := by
  apply (he.const_mul C).mono' hf.aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (hn x)]
  have hh := Real.add_one_le_exp (f x/C)
  have hm := mul_le_mul_of_nonneg_left hh hC.le
  rw [mul_add, mul_div_cancel₀ _ hC.ne'] at hm
  linarith
lemma integral_le_of_exp_integral_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Measurable f)
    (hn : ∀ x, 0 ≤ f x) {C K : ℝ} (hC : 0 < C)
    (he : Integrable (fun x => Real.exp (f x/C)) μ)
    (hb : (∫ x, Real.exp (f x/C) ∂μ) ≤ Real.exp K) : (∫ x, f x ∂μ) ≤ C*K := by
  have hi := integrable_of_integrable_exp_div μ f hf hn hC he
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (by simp) (hi.div_const C) he
  rw [integral_div] at hj
  have h := Real.exp_le_exp.mp (hj.trans hb)
  exact (div_le_iff₀ hC).mp h |>.trans_eq (mul_comm K C)
end SqrtDiffusion.Channel
