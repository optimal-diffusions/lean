import DiffusionLower.Revision20261203.PreprocessingSineOrthantAnalytic

/-! Actual scalar signed witness in the small-smoothing family. Its
latent payload is a sine tilt of a true Gaussian and the output uses fresh,
independent Gaussian noise, not an abstract positive Fourier coefficient. -/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section

private theorem integral_gaussian_sine_product (v : ℝ≥0) (a b : ℝ) :
    (∫ x, sin (a*x)*sin (b*x) ∂gaussianReal 0 v)=
      (exp (-(v:ℝ)*(a-b)^2/2)-exp (-(v:ℝ)*(a+b)^2/2))/2 := by
  have hI (c : ℝ) : Integrable (fun x => cos (c*x)) (gaussianReal 0 v) := by
    apply Integrable.mono' (integrable_const (1:ℝ)) (by fun_prop)
    exact Filter.Eventually.of_forall (fun x => abs_cos_le_one _)
  have h x : sin (a*x)*sin (b*x)=(cos ((a-b)*x)-cos ((a+b)*x))/2 := by
    rw [sub_mul,add_mul,cos_sub,cos_add]
    ring
  simp_rw [h,div_eq_mul_inv]
  rw [integral_mul_const,integral_sub (hI _) (hI _),integral_gaussian_cosine,integral_gaussian_cosine]
  simp only [mul_zero, cos_zero, mul_one]
  rw [show -(v:ℝ)*(a-b)^2/2 = -((v:ℝ)*(a-b)^2*2⁻¹) by ring,
    show -(v:ℝ)*(a+b)^2/2 = -((v:ℝ)*(a+b)^2*2⁻¹) by ring]
  simp only [neg_mul]

def sineTiltedGaussian (a w sig : ℝ) : Measure ℝ :=
  (gaussianReal 0 1).withDensity (fun x => ENNReal.ofReal (1+w*sig*sin (a*x)))

theorem sineTiltedGaussian_integral_sine {a b w sig : ℝ}
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hsig : |sig|=1) :
    (∫ x, sig*sin (b*x) ∂sineTiltedGaussian a w sig) =
      (w/2)*(exp (-(a-b)^2/2)-exp (-(a+b)^2/2)) := by
  have hS : sig^2=1 := by
    by_cases h : 0 ≤ sig
    · rw [abs_of_nonneg h] at hsig
      simp [hsig]
    · rw [abs_of_neg (lt_of_not_ge h)] at hsig
      nlinarith only [congrArg (·^2) hsig]
  have hW (x : ℝ) : 0 ≤ 1+w*sig*sin (a*x) := by
    have h1 : |w*sig*sin (a*x)|≤1 := by
      rw [abs_mul,abs_mul,abs_of_nonneg hw,hsig,mul_one]
      exact (mul_le_of_le_one_right hw (abs_sin_le_one _)).trans hw'
    linarith [(abs_le.1 h1).1]
  have hD : Measurable (fun x => ENNReal.ofReal (1+w*sig*sin (a*x))) := by fun_prop
  have hI (c : ℝ) : Integrable (fun x => sin (c*x)) (gaussianReal 0 1) := by
    apply Integrable.mono' (integrable_const (1:ℝ)) (by fun_prop)
    exact Filter.Eventually.of_forall (fun x => abs_sin_le_one _)
  have hI' : Integrable (fun x => sin (a*x)*sin (b*x)) (gaussianReal 0 1) := by
    apply Integrable.mono' (integrable_const (1:ℝ)) (by fun_prop)
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (abs_sin_le_one _)
  rw [sineTiltedGaussian,integral_withDensity_eq_integral_toReal_smul hD
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have hF (x : ℝ) : (ENNReal.ofReal (1+w*sig*sin (a*x))).toReal • (sig*sin (b*x)) =
      sig*sin (b*x)+w*(sin (a*x)*sin (b*x)) := by
    rw [ENNReal.toReal_ofReal (hW x),smul_eq_mul]
    linear_combination (w*sin (a*x)*sin (b*x))*hS
  simp_rw [hF]
  rw [integral_add ((hI _).const_mul _) (hI'.const_mul _),integral_const_mul,integral_const_mul,
    integral_gaussian_sine,integral_gaussian_sine_product]
  simp
  ring

theorem signed_payload_after_literal_noise {a b w sig : ℝ}
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hsig : |sig|=1) (δ : ℝ≥0) :
    (∫ x, (∫ g, sig*sin (b*(x+g)) ∂gaussianReal 0 δ) ∂sineTiltedGaussian a w sig)=
      exp (-(δ:ℝ)*b^2/2)*(w/2)*(exp (-(a-b)^2/2)-exp (-(a+b)^2/2)) := by
  have hg (x : ℝ) :
      (∫ g, sig*sin (b*(x+g)) ∂gaussianReal 0 δ)=
      exp (-(δ:ℝ)*b^2/2)*(sig*sin (b*x)) := by
    rw [integral_const_mul,← integral_map (φ:=fun y : ℝ => x+y) (f:=fun y : ℝ => sin (b*y))
      (by fun_prop) (by fun_prop),
      gaussianReal_map_const_add,zero_add,integral_gaussian_sine]
    ring
  simp_rw [hg]
  rw [integral_const_mul,sineTiltedGaussian_integral_sine hw hw' hsig]
  ring


theorem signed_payload_after_literal_noise_matched {a w sig : ℝ}
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hsig : |sig|=1) (δ : ℝ≥0) :
    (∫ x, (∫ g, sig*sin (a*(x+g)/(1+(δ:ℝ))) ∂gaussianReal 0 δ) ∂sineTiltedGaussian a w sig)=
      (w/2)*exp (-(δ:ℝ)*a^2/(2*(1+(δ:ℝ))))*
        (1-exp (-2*a^2/(1+(δ:ℝ)))) := by
  let b := a/(1+(δ:ℝ))
  have hE (x g : ℝ) : a*(x+g)/(1+(δ:ℝ))=b*(x+g) := by unfold b; ring
  simp_rw [hE]
  rw [signed_payload_after_literal_noise hw hw' hsig]
  have hDen : 0 < 1+(δ:ℝ) := by positivity
  have h1 : -(δ:ℝ)*b^2/2 + -(a-b)^2/2 = -(δ:ℝ)*a^2/(2*(1+(δ:ℝ))) := by
    unfold b
    field_simp [hDen.ne']
    ring
  have h2 : -(δ:ℝ)*b^2/2+ -(a+b)^2/2 =
      -(δ:ℝ)*a^2/(2*(1+(δ:ℝ)))+-2*a^2/(1+(δ:ℝ)) := by
    unfold b
    field_simp [hDen.ne']
    ring
  rw [mul_comm (exp _),mul_assoc,mul_sub,← exp_add,← exp_add,h1,h2,exp_add]
  ring

theorem signed_payload_after_literal_noise_constant {a w sig : ℝ}
    (ha : 3 ≤ a) (hw : 0 ≤ w) (hw' : w ≤ 1) (hsig : |sig|=1)
    (δ : ℝ≥0) (hδ : (δ:ℝ) ≤ 1) (hFreq : (δ:ℝ)*a^2 ≤ 1/100) :
    (2/5:ℝ)*w ≤
      ∫ x, (∫ g, sig*sin (a*(x+g)/(1+(δ:ℝ))) ∂gaussianReal 0 δ) ∂sineTiltedGaussian a w sig := by
  rw [signed_payload_after_literal_noise_matched hw hw' hsig]
  have hd : 0 ≤ (δ:ℝ) := δ.coe_nonneg
  have h0 : -(δ:ℝ)*a^2/(2*(1+(δ:ℝ))) ≥ -1/200 := by
    have H : 0 < 2*(1+(δ:ℝ)) := by positivity
    change (-1/200:ℝ) ≤ -(δ:ℝ)*a^2/(2*(1+(δ:ℝ)))
    rw [le_div_iff₀ H]
    nlinarith
  have hD : (199/200:ℝ) ≤ exp (-(δ:ℝ)*a^2/(2*(1+(δ:ℝ)))) := by
    have h := add_one_le_exp (-(δ:ℝ)*a^2/(2*(1+(δ:ℝ))))
    linarith
  have hW : exp (-2*a^2/(1+(δ:ℝ))) ≤ 1/10 := by
    have H : 0 < (1+(δ:ℝ)) := by positivity
    have hT : 9 ≤ 2*a^2/(1+(δ:ℝ)) := by
      rw [le_div_iff₀ H]
      nlinarith
    rw [show -2*a^2/(1+(δ:ℝ)) = -(2*a^2/(1+(δ:ℝ))) by ring,exp_neg,one_div]
    exact inv_anti₀ (by norm_num)
      (by linarith [add_one_le_exp (2*a^2/(1+(δ:ℝ)))])
  calc
    _ ≤ (w/2)*(199/200)*(9/10) := by nlinarith
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hD (by positivity))
      (by linarith) (by norm_num) (by positivity)
end
end DiffusionLower.Revision20261203
