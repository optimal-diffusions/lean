import SqrtDiffusion.Predictor.ComplexTimeDenominator

/-! # Actual complex coefficients in the five-term scalar trace -/
noncomputable section
namespace SqrtDiffusion.Predictor

theorem norm_complex_trace_square_coefficient {τ : ℂ} (hτ : ‖τ‖≤1/2) :
    ‖(Complex.exp τ+1)/(2*Complex.exp τ)‖≤2 := by
  have he := Complex.exp_ne_zero τ
  have hi := norm_complexExp_inv_le_two hτ
  have hid : (Complex.exp τ+1)/(2*Complex.exp τ)=(1+(Complex.exp τ)⁻¹)/2 := by field_simp
  rw [hid,norm_div]
  have ht := norm_add_le (1:ℂ) (Complex.exp τ)⁻¹
  norm_num only [norm_one,Complex.norm_ofNat] at *
  linarith

theorem norm_complex_trace_covariance_coefficient {τ : ℂ} (hτ : ‖τ‖≤1/2) :
    ‖(Complex.exp τ-1)/(2*Complex.exp τ)‖≤2*‖τ‖ := by
  have he := Complex.exp_ne_zero τ
  have hi := norm_complexExp_inv_le_two hτ
  have hd := Complex.norm_exp_sub_one_le (hτ.trans (by norm_num : (1:ℝ)/2≤1))
  have hid : (Complex.exp τ-1)/(2*Complex.exp τ)=(Complex.exp τ-1)*(Complex.exp τ)⁻¹/2 := by
    field_simp
  rw [hid,norm_div,norm_mul]
  norm_num only [Complex.norm_ofNat]
  have hm := mul_le_mul hd hi (norm_nonneg _) (by positivity : 0≤2*‖τ‖)
  linarith

end SqrtDiffusion.Predictor
