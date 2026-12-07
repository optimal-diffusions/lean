import SqrtDiffusion.Predictor.NovemberPicardReal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A sharp two-endpoint exponential comparison. It controls complex
posterior differences without requiring a nonzero interpolated partition. -/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.Posterior

theorem norm_cexp_sub_cexp_le_endpoint_average (a b : ℂ) :
    ‖Complex.exp a-Complex.exp b‖ ≤
      ((‖Complex.exp a‖+‖Complex.exp b‖)/2)*‖a-b‖ := by
  let F := fun r : ℝ => Complex.exp (b+(r:ℂ)*(a-b))
  let G := fun r : ℝ => (a-b)*F r
  let A := ‖Complex.exp a‖
  let B := ‖Complex.exp b‖
  let L := fun r : ℝ => ‖a-b‖*((A-B)*r+B)
  have hG : Continuous G := by unfold G F; fun_prop
  have hL : Continuous L := by unfold L; fun_prop
  have hi : IntervalIntegrable G volume 0 1 :=
    hG.continuousOn.intervalIntegrable
  have hLi : IntervalIntegrable L volume 0 1 :=
    hL.continuousOn.intervalIntegrable
  have hDer (r : ℝ) : HasDerivAt F (G r) r := by
    have hcast : HasDerivAt (fun r : ℝ => (r:ℂ)) (1:ℂ) r := Complex.ofRealCLM.hasDerivAt
    have hi : HasDerivAt (fun u : ℝ => b+(u:ℂ)*(a-b)) (a-b) r := by
      simpa only [one_mul] using (hcast.mul_const (a-b)).const_add b
    simpa only [F,G,smul_eq_mul,Function.comp_def] using (Complex.hasDerivAt_exp (b+(r:ℂ)*(a-b))).scomp r hi
  have heq : (∫ r in (0:ℝ)..1, G r) = Complex.exp a-Complex.exp b := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hDer r) hi
    simpa [F,show b+(a-b)=a by ring] using h
  have hLbd (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : ‖G r‖ ≤ L r := by
    dsimp [G, L, F]
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hAffine : (b+(r:ℂ)*(a-b)).re = r*a.re+(1-r)*b.re := by
      simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        Complex.sub_re,zero_mul,sub_zero]
      ring
    rw [Complex.norm_exp,hAffine]
    calc
      _ ≤ r*Real.exp a.re+(1-r)*Real.exp b.re :=
        convexOn_exp.2 (mem_univ a.re) (mem_univ b.re) hr.1 (sub_nonneg.mpr hr.2) (by ring)
      _ = (A-B)*r+B := by
        simp only [A,B,Complex.norm_exp]
        ring
  have hIntegral : (∫ r in (0:ℝ)..1, L r) =
      ((A+B)/2)*‖a-b‖ := by
    have h := intervalIntegral.integral_add
      (f := fun r : ℝ => (A-B)*r) (g := fun _ : ℝ => B) (μ := volume) (a := 0) (b := 1)
      ((continuous_const.mul continuous_id).continuousOn.intervalIntegrable)
      intervalIntegrable_const
    unfold L
    rw [intervalIntegral.integral_const_mul,h,intervalIntegral.integral_const_mul,
      integral_id,intervalIntegral.integral_const]
    simp only [sub_zero,one_pow,
      one_smul]
    ring
  rw [← heq]
  exact (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans
    ((intervalIntegral.integral_mono_on (by norm_num) hi.norm hLi hLbd).trans_eq hIntegral)


/-- The pointwise product-symmetrized bound for two normalized complex
tilts. Only the endpoint partition factors enter the inequality. -/
theorem norm_twoTilt_product_sub_le {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : Ω → EuclideanSpace ℝ ι) (φ₀ φ₁ : Ω → ℂ)
    (c : ℂ) (v : EuclideanSpace ℂ ι)
    (hφ : ∀ y, φ₁ y-φ₀ y = c+complexBilinearRealDot v (Y y))
    (x y : Ω) :
    let ρ₀ := normalizedDensity μ (Complex.exp ∘ φ₀)
    let ρ₁ := normalizedDensity μ (Complex.exp ∘ φ₁)
    ‖ρ₁ x * ρ₀ y - ρ₀ x * ρ₁ y‖ ≤
      ((‖ρ₁ x*ρ₀ y‖+‖ρ₀ x*ρ₁ y‖)/2) * ‖complexBilinearRealDot v (Y x-Y y)‖ := by
  dsimp only
  let a := φ₁ x+φ₀ y
  let b := φ₀ x+φ₁ y
  let Z := partition μ (Complex.exp ∘ φ₁)*partition μ (Complex.exp ∘ φ₀)
  have hdiff : a-b = complexBilinearRealDot v (Y x-Y y) := by
    have he : complexBilinearRealDot v (Y x-Y y) =
        complexBilinearRealDot v (Y x)-complexBilinearRealDot v (Y y) := by
      simp only [complexBilinearRealDot,PiLp.sub_apply,Complex.ofReal_sub,mul_sub,
        Finset.sum_sub_distrib]
    rw [he]
    change (φ₁ x+φ₀ y)-(φ₀ x+φ₁ y) = _
    linear_combination hφ x - hφ y
  have h₁ : normalizedDensity μ (Complex.exp ∘ φ₁) x *
      normalizedDensity μ (Complex.exp ∘ φ₀) y = Complex.exp a/Z := by
    simp only [normalizedDensity,Function.comp_def,a,Z,Complex.exp_add]
    ring
  have h₀ : normalizedDensity μ (Complex.exp ∘ φ₀) x *
      normalizedDensity μ (Complex.exp ∘ φ₁) y = Complex.exp b/Z := by
    simp only [normalizedDensity,Function.comp_def,b,Z,Complex.exp_add]
    ring
  rw [h₁,h₀,← sub_div,norm_div,norm_div,norm_div,← hdiff]
  refine (div_le_div_of_nonneg_right (norm_cexp_sub_cexp_le_endpoint_average a b) (norm_nonneg Z)).trans_eq ?_
  ring


/-- Exact product symmetrization of the difference of two normalized
weighted means, with all Bochner integrability obligations discharged. -/
theorem integral_twoTilt_mean_sub_symmetrize {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (f w₀ w₁ : Ω → ℂ)
    (h₀ : Integrable w₀ μ) (h₁ : Integrable w₁ μ)
    (hf₀ : Integrable (fun x => f x*w₀ x) μ)
    (hf₁ : Integrable (fun x => f x*w₁ x) μ)
    (hn₀ : (∫ x, w₀ x ∂μ) = 1) (hn₁ : (∫ x, w₁ x ∂μ) = 1) :
    let J := fun xy : Ω × Ω => (f xy.1-f xy.2) *
      (w₁ xy.1*w₀ xy.2-w₀ xy.1*w₁ xy.2)
    Integrable J (μ.prod μ) ∧
      (∫ x, f x*w₁ x ∂μ)-(∫ x, f x*w₀ x ∂μ) =
        (∫ xy, J xy ∂μ.prod μ)/2 := by
  let F₁ := fun xy : Ω × Ω => (f xy.1*w₁ xy.1)*w₀ xy.2
  let F₂ := fun xy : Ω × Ω => (f xy.1*w₀ xy.1)*w₁ xy.2
  let F₃ := fun xy : Ω × Ω => w₁ xy.1*(f xy.2*w₀ xy.2)
  let F₄ := fun xy : Ω × Ω => w₀ xy.1*(f xy.2*w₁ xy.2)
  let J := fun xy : Ω × Ω => (f xy.1-f xy.2) *
      (w₁ xy.1*w₀ xy.2-w₀ xy.1*w₁ xy.2)
  change Integrable J (μ.prod μ) ∧ _
  have he : J = F₁-F₂-F₃+F₄ := by
    funext xy
    simp only [J,F₁,F₂,F₃,F₄,Pi.add_apply,Pi.sub_apply]
    ring
  have hi₁ : Integrable F₁ (μ.prod μ) := hf₁.mul_prod h₀
  have hi₂ : Integrable F₂ (μ.prod μ) := hf₀.mul_prod h₁
  have hi₃ : Integrable F₃ (μ.prod μ) := h₁.mul_prod hf₀
  have hi₄ : Integrable F₄ (μ.prod μ) := h₀.mul_prod hf₁
  have hi : Integrable J (μ.prod μ) := by
    rw [he]
    exact ((hi₁.sub hi₂).sub hi₃).add hi₄
  refine ⟨hi,?_⟩
  change _ = (∫ xy, J xy ∂μ.prod μ)/2
  have hJ : (∫ xy, J xy ∂μ.prod μ) =
      (∫ xy, F₁ xy ∂μ.prod μ)-(∫ xy, F₂ xy ∂μ.prod μ)-
        (∫ xy, F₃ xy ∂μ.prod μ)+(∫ xy, F₄ xy ∂μ.prod μ) := by
    rw [he]
    calc
      _ = (∫ xy, (F₁-F₂-F₃) xy ∂μ.prod μ)+(∫ xy, F₄ xy ∂μ.prod μ) :=
        integral_add ((hi₁.sub hi₂).sub hi₃) hi₄
      _ = ((∫ xy, (F₁-F₂) xy ∂μ.prod μ)-(∫ xy, F₃ xy ∂μ.prod μ))+
          (∫ xy, F₄ xy ∂μ.prod μ) :=
        congrArg (fun w => w + ∫ xy, F₄ xy ∂μ.prod μ) (integral_sub (hi₁.sub hi₂) hi₃)
      _ = _ := congrArg
        (fun w => w - (∫ xy, F₃ xy ∂μ.prod μ) + (∫ xy, F₄ xy ∂μ.prod μ))
        (integral_sub hi₁ hi₂)
  rw [hJ]
  dsimp only [F₁,F₂,F₃,F₄]
  rw [integral_prod_mul (fun x => f x*w₁ x) w₀,
    integral_prod_mul (fun x => f x*w₀ x) w₁,
    integral_prod_mul w₁ (fun x => f x*w₀ x),
    integral_prod_mul w₀ (fun x => f x*w₁ x), hn₀,hn₁]
  ring

end SqrtDiffusion.Posterior
