import SqrtDiffusion.Posterior.InterpolationBounds

/-! Weighted interpolation remainders retain the individual likelihood costs.
The old flattened theorem remains unchanged. No dimension or family-size factor is introduced. -/
noncomputable section
open scoped BigOperators
namespace SqrtDiffusion.Posterior
variable {ι : Type*}

/-- Scalar coercivity compatible with a weighted Cauchy argument. -/
theorem sq_le_four_one_add_abs_mul_exp_remainder (x : ℝ) :
    x^2≤4*(1+|x|)*(Real.exp x-1-x) := by
  have hrem : 0≤Real.exp x-1-x := by linarith [Real.add_one_le_exp x]
  have hx := min_sq_abs_le_four_exp_remainder x
  by_cases hsmall : |x|≤1
  · have hs := sq_le_four_exp_remainder hsmall
    nlinarith [mul_nonneg (abs_nonneg x) hrem]
  · have hs : |x|≤x^2 := by nlinarith [sq_abs x]
    rw [min_eq_right hs] at hx
    have hm := mul_le_mul_of_nonneg_left hx (abs_nonneg x)
    nlinarith [sq_abs x]

/-- The small weighted-log branch preserves the individual exponential remainders. -/
theorem weighted_abs_sum_sq_le_six_weighted_remainder (s : Finset ι) (α ℓ : ι → ℝ)
    (hα : ∀ i∈s, 0≤α i) (hcap : 2*∑ i∈s, α i≤1)
    (hsmall : ∑ i∈s, α i*|ℓ i|≤1) :
    (∑ i∈s, α i*|ℓ i|)^2≤6*∑ i∈s, α i*(Real.exp (ℓ i)-1-ℓ i) := by
  have hrem (i) : 0≤Real.exp (ℓ i)-1-ℓ i := by linarith [Real.add_one_le_exp (ℓ i)]
  have hc : (∑ i∈s, α i*|ℓ i|)^2≤
      (∑ i∈s, α i*(1+|ℓ i|))*∑ i∈s, 4*α i*(Real.exp (ℓ i)-1-ℓ i) := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (fun i hi => mul_nonneg (hα i hi) (by positivity))
      (fun i hi => mul_nonneg (mul_nonneg (by norm_num) (hα i hi)) (hrem i))
    intro i hi
    have hs := mul_le_mul_of_nonneg_left (sq_le_four_one_add_abs_mul_exp_remainder (ℓ i)) (sq_nonneg (α i))
    simpa only [mul_pow,sq_abs] using hs.trans_eq (by ring)
  have he : (∑ i∈s, α i*(1+|ℓ i|))=(∑ i∈s, α i)+(∑ i∈s, α i*|ℓ i|) := by
    simp only [mul_add,mul_one,Finset.sum_add_distrib]
  have hf : (∑ i∈s, 4*α i*(Real.exp (ℓ i)-1-ℓ i))=
      4*∑ i∈s, α i*(Real.exp (ℓ i)-1-ℓ i) := by
    rw [Finset.mul_sum]; congr 1; ext i; ring
  rw [he,hf] at hc
  have hr : 0≤∑ i∈s, α i*(Real.exp (ℓ i)-1-ℓ i) :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hα i hi) (hrem i))
  have hm := mul_le_mul_of_nonneg_right (show
    (∑ i∈s, α i)+(∑ i∈s, α i*|ℓ i|)≤3/2 by linarith) (mul_nonneg (by norm_num : (0:ℝ)≤4) hr)
  nlinarith

/-- Weighted small-exponent interpolation estimate, with the same sector assumptions. -/
theorem interpolation_remainders_small_weighted (s : Finset ι) (σ : ι → ℂ) (ℓ : ι → ℝ)
    (K : ℝ) (hK : 0≤K) (hre : ∀ i∈s, 0≤(σ i).re)
    (him : ∀ i∈s, |(σ i).im|≤K*(σ i).re)
    (hcap : 2*∑ i∈s, (σ i).re≤1)
    (hsmall : ∑ i∈s, (σ i).re*|ℓ i|≤1) :
    ‖Complex.exp (∑ i∈s, σ i*(ℓ i:ℂ))-1-∑ i∈s, σ i*(ℓ i:ℂ)‖+
      ‖Complex.exp (∑ i∈s, σ i*(ℓ i:ℂ))-1‖^2≤
      (6*(1+K)^2*(Real.exp (1+K)+(Real.exp (1+K))^2))*
        ∑ i∈s, (σ i).re*(Real.exp (ℓ i)-1-ℓ i) := by
  have hnorm := norm_sum_mul_real_le s σ ℓ K hre him
  have hball : ‖∑ i∈s, σ i*(ℓ i:ℂ)‖≤1+K := hnorm.trans (by nlinarith)
  have hs := weighted_abs_sum_sq_le_six_weighted_remainder s (fun i => (σ i).re) ℓ hre hcap hsmall
  calc
    _ ≤ (Real.exp (1+K)+(Real.exp (1+K))^2)*‖∑ i∈s, σ i*(ℓ i:ℂ)‖^2 :=
      complex_exp_remainders_le_on_ball hball
    _ ≤ (Real.exp (1+K)+(Real.exp (1+K))^2)*((1+K)*∑ i∈s, (σ i).re*|ℓ i|)^2 := by gcongr
    _ = ((1+K)^2*(Real.exp (1+K)+(Real.exp (1+K))^2))*(∑ i∈s, (σ i).re*|ℓ i|)^2 := by ring
    _ ≤ ((1+K)^2*(Real.exp (1+K)+(Real.exp (1+K))^2))*(6*∑ i∈s, (σ i).re*(Real.exp (ℓ i)-1-ℓ i)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

/-- The established large-branch proof before its final loss of individual weights. -/
theorem interpolation_remainders_large_weighted (s : Finset ι) (σ : ι → ℂ) (ℓ : ι → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hcap : 2 * ∑ i ∈ s, (σ i).re ≤ 1)
    (hlarge : 1 < ∑ i ∈ s, (σ i).re * |ℓ i|) :
    ‖Complex.exp (∑ i ∈ s, σ i * (ℓ i : ℂ)) - 1 -
      ∑ i ∈ s, σ i * (ℓ i : ℂ)‖ +
      ‖Complex.exp (∑ i ∈ s, σ i * (ℓ i : ℂ)) - 1‖ ^ 2 ≤
        (118 + 8 * K) *
          ∑ i ∈ s, (σ i).re * (Real.exp (ℓ i) - 1 - ℓ i) := by
  let z : ℂ := ∑ i ∈ s, σ i * (ℓ i : ℂ)
  let S : ℝ := ∑ i ∈ s, (σ i).re * |ℓ i|
  let P : ℝ := ∑ i ∈ s, (σ i).re * max (ℓ i) 0
  let R : ℝ := ∑ i ∈ s, (σ i).re * (Real.exp (ℓ i) - 1 - ℓ i)
  have hz : ‖z‖ ≤ (1 + K) * S := norm_sum_mul_real_le s σ ℓ K hre him
  have hreP : z.re ≤ P := by
    simp only [z, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, P]
    exact Finset.sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_left (le_max_left (ℓ i) 0) (hre i hi))
  have hPS : P ≤ S := by
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (hre i hi)
  have hA : ‖Complex.exp z‖ ≤ Real.exp P := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr hreP
  have hAsq : ‖Complex.exp z‖ ^ 2 ≤ Real.exp (2 * P) := by
    calc
      _ ≤ (Real.exp P) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hA 2
      _ = Real.exp (2 * P) := by rw [pow_two, ← Real.exp_add, ← two_mul]
  have hExp : Real.exp (2 * P) ≤ 1 + 2 * S + 2 * R :=
    (exp_two_weighted_pos_le s (fun i => (σ i).re) ℓ hre hcap).trans (by linarith)
  have hSR : S ≤ 8 * R := weighted_abs_sum_le_eight_remainder s
    (fun i => (σ i).re) ℓ hre (by linarith) hlarge
  have hdiff : ‖Complex.exp z - 1‖ ≤ ‖Complex.exp z‖ + 1 := by
    simpa using norm_sub_le (Complex.exp z) (1 : ℂ)
  have hlin : ‖Complex.exp z - 1 - z‖ ≤ ‖Complex.exp z‖ + 1 + ‖z‖ :=
    (norm_sub_le _ _).trans (add_le_add hdiff le_rfl)
  have hdiffsq : ‖Complex.exp z - 1‖ ^ 2 ≤ 2 * ‖Complex.exp z‖ ^ 2 + 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hdiff 2
    nlinarith [sq_nonneg (‖Complex.exp z‖ - 1)]
  have hAnorm : ‖Complex.exp z‖ ≤ ‖Complex.exp z‖ ^ 2 + 1 := by
    nlinarith [sq_nonneg (‖Complex.exp z‖ - 1 / 2)]
  have hbound : ‖Complex.exp z - 1 - z‖ + ‖Complex.exp z - 1‖ ^ 2 ≤
      (118 + 8 * K) * R := by
    have hSlarge : 1 < S := hlarge
    have hRA : ‖Complex.exp z‖ ^ 2 ≤ 1 + 2 * S + 2 * R := hAsq.trans hExp
    have hscaled := mul_le_mul_of_nonneg_left hSR (by linarith : 0 ≤ 14 + K)
    nlinarith
  exact hbound

/-- The complete complex remainder retains each original coefficient weight. -/
theorem interpolation_remainders_weighted (s : Finset ι) (σ : ι → ℂ) (ℓ : ι → ℝ)
    (K : ℝ) (hK : 0≤K) (hre : ∀ i∈s, 0≤(σ i).re)
    (him : ∀ i∈s, |(σ i).im|≤K*(σ i).re)
    (hcap : 2*∑ i∈s, (σ i).re≤1) :
    ‖Complex.exp (∑ i∈s, σ i*(ℓ i:ℂ))-1-∑ i∈s, σ i*(ℓ i:ℂ)‖+
      ‖Complex.exp (∑ i∈s, σ i*(ℓ i:ℂ))-1‖^2≤
      (2*interpolationRemainderConstant K)*∑ i∈s, (σ i).re*(Real.exp (ℓ i)-1-ℓ i) := by
  have hr : 0≤∑ i∈s, (σ i).re*(Real.exp (ℓ i)-1-ℓ i) := Finset.sum_nonneg
    (fun i hi => mul_nonneg (hre i hi) (by linarith [Real.add_one_le_exp (ℓ i)]))
  have hE : 0≤(1+K)^2*(Real.exp (1+K)+(Real.exp (1+K))^2) := by positivity
  by_cases hs : ∑ i∈s, (σ i).re*|ℓ i|≤1
  · exact (interpolation_remainders_small_weighted s σ ℓ K hK hre him hcap hs).trans
      (mul_le_mul_of_nonneg_right (by unfold interpolationRemainderConstant; nlinarith) hr)
  · exact (interpolation_remainders_large_weighted s σ ℓ K hK hre him hcap (lt_of_not_ge hs)).trans
      (mul_le_mul_of_nonneg_right (by unfold interpolationRemainderConstant; nlinarith) hr)

end SqrtDiffusion.Posterior
