import SqrtDiffusion.Predictor.NovemberFluxTransport
import SqrtDiffusion.Predictor.NovemberPicardTimeDomain

/-! The two signed linear coefficients are positive off the origin-scale
cap of the actual taper. Both signs use one elementary scalar proof. -/
noncomputable section
open Set
namespace SqrtDiffusion.Predictor.NovemberCausal

theorem abs_signedComplexValue_le (σ : ℝ) (hσ : |σ| ≤ 1) (z : ℂ) :
    |signedComplexValue σ z| ≤ 2*‖z‖ := by
  unfold signedComplexValue
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,two_mul]
  exact add_le_add (Complex.abs_re_le_norm _) ((mul_le_mul hσ (Complex.abs_im_le_norm _)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul _))

private theorem signedComplexValue_add (σ : ℝ) (x y : ℂ) :
    signedComplexValue σ (x+y) = signedComplexValue σ x+signedComplexValue σ y := by
  simp only [signedComplexValue,Complex.add_re,Complex.add_im]
  ring

/-- Positivity from the disk witness: this weaker absolute constant than
the paper's is enough for the same near/far argument. -/
theorem fluxLinearCoeff_lower_of_taper_witness (t : ℂ) (u τ γ σ : ℝ)
    (hu : 0 ≤ u) (hτ : τ ≤ u) (hγ : 0 ≤ γ) (hγ₀ : γ ≤ 1/16)
    (hσ : |σ| ≤ 1) (ht : ‖t‖ ≤ 1/4)
    (hDisk : ‖t-(u:ℂ)‖ ≤ 2*γ*(u+τ)) :
    u/12 ≤ fluxLinearCoeff σ t := by
  let x := t.re
  let y := t.im
  have hu4 : ‖t-(u:ℂ)‖ ≤ u/4 := by
    calc
      _ ≤ 2*γ*(u+τ) := hDisk
      _ ≤ 2*γ*(2*u) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ u/4 := by nlinarith only [mul_le_mul_of_nonneg_right hγ₀ hu]
  have hxAbs : |x-u| ≤ u/4 := by
    have h := (Complex.abs_re_le_norm (t-(u:ℂ))).trans hu4
    simpa only [x,Complex.sub_re,Complex.ofReal_re] using h
  have hyAbs : |y| ≤ u/4 := by
    have h := (Complex.abs_im_le_norm (t-(u:ℂ))).trans hu4
    simpa only [y,Complex.sub_im,Complex.ofReal_im,sub_zero] using h
  have hx : 3*u/4 ≤ x := by linarith [(abs_le.mp hxAbs).1]
  have hx0 : 0 ≤ x := by linarith
  have hxMax : x ≤ 1/4 := (Complex.re_le_norm t).trans ht
  have hyx : |y| ≤ x/3 := hyAbs.trans (by linarith)
  have hn : ‖t‖^2 ≤ (10/9:ℝ)*x^2 := by
    have hysq := pow_le_pow_left₀ (abs_nonneg _) hyx 2
    rw [sq_abs] at hysq
    rw [Complex.sq_norm,Complex.normSq_apply]
    change x*x+y*y ≤ _
    nlinarith only [hysq]
  have hsq : 2*‖t‖^2 ≤ (5/9:ℝ)*x := by
    have hX := mul_nonneg hx0 (show 0 ≤ 1/4-x by linarith)
    nlinarith only [hn,hX]
  have hR : |signedComplexValue σ (Complex.exp t-1-t)| ≤ (5/9:ℝ)*x :=
    (abs_signedComplexValue_le σ hσ _).trans
      ((mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_sub_id_le (ht.trans (by norm_num)))
        (by norm_num)).trans hsq)
  have hlin : (2/3:ℝ)*x ≤ signedComplexValue σ t := by
    have hsy : |σ*y| ≤ |y| := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hσ (abs_nonneg _)).trans_eq (one_mul _)
    change _ ≤ x+σ*y
    linarith [(abs_le.mp hsy).1,hyx]
  unfold fluxLinearCoeff
  rw [show Complex.exp t-1 = t+(Complex.exp t-1-t) by ring,signedComplexValue_add]
  linarith only [hlin,(abs_le.mp hR).1,hx]

/-- A point on the taper is either on the small-time cap, or each signed
linear coefficient is at least an absolute multiple of its time norm. -/
theorem small_or_positive_fluxCoeff_of_taper (H γ τ : ℝ) (t : ℂ)
    (hγ : 0 ≤ γ) (hγ₀ : γ ≤ 1/16) (ht : ‖t‖ ≤ 1/4)
    (hT : t ∈ centeredPicardTimeDomain H γ τ) :
    ‖t‖ ≤ (1+4*γ)*τ ∨ ∀ σ : ℝ, |σ| ≤ 1 → ‖t‖/15 ≤ fluxLinearCoeff σ t := by
  obtain ⟨u,hu,hb⟩ := hT
  have hDisk : ‖t-(u:ℂ)‖ ≤ 2*γ*(u+τ) := by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hb
  have hNorm : ‖t‖ ≤ 2*γ*(u+τ)+u := by
    have hl : ‖t‖ ≤ ‖t-(u:ℂ)‖+‖(u:ℂ)‖ := norm_le_norm_sub_add _ _
    rw [Complex.norm_real,Real.norm_of_nonneg hu.1] at hl
    exact hl.trans (add_le_add hDisk le_rfl)
  by_cases hs : u ≤ τ
  · left
    have hd := mul_le_mul_of_nonneg_left (show u+τ ≤ 2*τ by linarith)
      (show 0 ≤ 2*γ by positivity)
    linarith only [hNorm,hd,hs]
  · right
    intro σ hσ
    have hτ : τ ≤ u := le_of_not_ge hs
    have hCoef := fluxLinearCoeff_lower_of_taper_witness t u τ γ σ hu.1 hτ hγ hγ₀ hσ ht hDisk
    have hd := mul_le_mul_of_nonneg_left (show u+τ ≤ 2*u by linarith)
      (show 0 ≤ 2*γ by positivity)
    have hf := mul_le_mul_of_nonneg_right hγ₀ hu.1
    linarith only [hNorm,hd,hf,hCoef]

/-- Uniform coefficient sizes needed in the conditional remainder at any
fixed time of norm at most a quarter. -/
theorem fluxCoeff_abs_bounds (t : ℂ) (σ : ℝ) (hσ : |σ| ≤ 1) (ht : ‖t‖ ≤ 1/4) :
    |fluxLinearCoeff σ t| ≤ 4*‖t‖ ∧ |fluxQuadraticCoeff σ t| ≤ 4*‖t‖^2 := by
  have he := Complex.norm_exp_sub_one_le (ht.trans (by norm_num))
  constructor
  · exact (abs_signedComplexValue_le σ hσ _).trans
      ((mul_le_mul_of_nonneg_left he (by norm_num)).trans_eq (by ring))
  · unfold fluxQuadraticCoeff
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
    refine (abs_signedComplexValue_le σ hσ _).trans ?_
    rw [norm_pow]
    have h := pow_le_pow_left₀ (norm_nonneg _) he 2
    nlinarith only [h]

end SqrtDiffusion.Predictor.NovemberCausal
