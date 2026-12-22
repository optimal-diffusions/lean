import DiffusionLower.Revision20261203.PreprocessingGaussianPathMGF

/-! From the exact circular interpolation estimate to the centered
Gaussian exponential bound. No Gaussian concentration axiom is used. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set Real
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2400000

variable {m : ℕ}

theorem gaussian_circular_exp_integrable (f : Euc m → ℝ) (D : Euc m → Euc m)
    (hD : Continuous D) (hf : ∀ x, HasFDerivAt f (innerSL ℝ (D x)) x)
    {K : ℝ} (hK : 0≤K) (hBound : ∀ x, ‖D x‖≤K) (a : ℝ) :
    Integrable (fun x => exp (a*f x)) (stdGaussian (Euc m)) := by
  let G := stdGaussian (Euc m)
  let F := fun p : Euc m × Euc m => ENNReal.ofReal (exp (a*(f p.2-f p.1)))
  have hC : Continuous f := continuous_iff_continuousAt.2 (fun x => (hf x).continuousAt)
  have hF : Measurable F := by unfold F; fun_prop
  have h := gaussian_circular_difference_mgf f D hD hf hK hBound a
  change (∫⁻ p, F p ∂G.prod G)≤_ at h
  rw [lintegral_prod _ hF.aemeasurable] at h
  have hMeas : Measurable (fun y => ENNReal.ofReal (exp (a*f y))) := by fun_prop
  have hMul (x : Euc m) : (∫⁻ y, F (x,y) ∂G)=
      ENNReal.ofReal (exp (-(a*f x)))*(∫⁻ y, ENNReal.ofReal (exp (a*f y)) ∂G) := by
    rw [← lintegral_const_mul _ hMeas]
    apply lintegral_congr
    intro y
    unfold F
    rw [← ENNReal.ofReal_mul (exp_nonneg _),← exp_add]
    congr 2
    ring
  simp_rw [hMul] at h
  refine ⟨(continuous_exp.comp (continuous_const.mul hC)).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun _ => exp_nonneg _))]
  by_contra! H
  rw [top_unique H] at h
  have hTop (x : Euc m) : ENNReal.ofReal (exp (-(a*f x)))*⊤=⊤ := by
    have hNe := (ENNReal.ofReal_pos.2 (exp_pos (-(a*f x)))).ne'
    simp [hNe]
  simp_rw [hTop] at h
  rw [lintegral_const,measure_univ,mul_one] at h
  exact ENNReal.ofReal_ne_top (top_unique h)

theorem gaussian_circular_centered_mgf (f : Euc m → ℝ) (D : Euc m → Euc m)
    (hD : Continuous D) (hf : ∀ x, HasFDerivAt f (innerSL ℝ (D x)) x)
    (hI : Integrable f (stdGaussian (Euc m)))
    {K : ℝ} (hK : 0≤K) (hBound : ∀ x, ‖D x‖≤K) (a : ℝ) :
    let G := stdGaussian (Euc m)
    let c := ∫ x, f x ∂G
    (∫⁻ y, ENNReal.ofReal (exp (a*(f y-c))) ∂G)≤
      ENNReal.ofReal (exp (K^2*(a*(π/2))^2/2)) := by
  intro G c
  have hC : Continuous f := continuous_iff_continuousAt.2 (fun x => (hf x).continuousAt)
  let F := fun p : Euc m × Euc m => ENNReal.ofReal (exp (a*(f p.2-f p.1)))
  have hF : Measurable F := by unfold F; fun_prop
  have h := gaussian_circular_difference_mgf f D hD hf hK hBound a
  change (∫⁻ p, F p ∂G.prod G)≤_ at h
  rw [lintegral_prod_symm _ hF.aemeasurable] at h
  refine le_trans ?_ h
  apply lintegral_mono
  intro y
  let g := fun x => a*(f y-f x)
  have hg : Integrable g G := ((integrable_const (f y)).sub hI).const_mul a
  have hgExp : Integrable (fun x => exp (g x)) G := by
    have H := (gaussian_circular_exp_integrable f D hD hf hK hBound (-a)).const_mul (exp (a*f y))
    convert H using 1
    funext x
    unfold g
    rw [← exp_add]
    congr 1
    ring
  have hj := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall (fun x => mem_univ (g x))) hg hgExp
  have he : (∫ x, g x ∂G)=a*(f y-c) := by
    unfold g c
    rw [integral_const_mul,integral_sub (integrable_const _) hI,integral_const,
      probReal_univ,one_smul]
  rw [he] at hj
  change ENNReal.ofReal (exp (a*(f y-c)))≤∫⁻ x, ENNReal.ofReal (exp (g x)) ∂G
  rw [← ofReal_integral_eq_lintegral_ofReal hgExp
    (Filter.Eventually.of_forall (fun x => exp_nonneg (g x)))]
  exact ENNReal.ofReal_le_ofReal hj

end
end DiffusionLower.Revision20261203
