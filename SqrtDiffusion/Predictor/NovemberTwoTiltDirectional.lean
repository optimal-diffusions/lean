import SqrtDiffusion.Predictor.NovemberTwoTiltExponential

/-! A dimension-free two-tilt comparison from only endpoint directional
second moments. No intermediate member of the line between starts is used. -/
noncomputable section
open MeasureTheory
namespace SqrtDiffusion.Posterior

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

omit [MeasurableSpace Ω] in
theorem directional_difference_product_le (f g : Ω → ℂ) (x y : Ω) :
    ‖f x-f y‖ * ‖g x-g y‖ ≤
      (‖f x‖^2+‖g x‖^2)+(‖f y‖^2+‖g y‖^2) := by
  calc
    _ ≤ (‖f x‖+‖f y‖)*(‖g x‖+‖g y‖) :=
      mul_le_mul (norm_sub_le _ _) (norm_sub_le _ _) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      nlinarith only [sq_nonneg ((‖f x‖+‖f y‖)-(‖g x‖+‖g y‖)),
        sq_nonneg (‖f x‖-‖f y‖), sq_nonneg (‖g x‖-‖g y‖)]

/-- Apply the endpoint exponential inequality and elementary scaled Young
to the symmetrized product. `f` and `g` are projections on unit directions
about a common center. `a` carries the magnitude of the coefficient
difference; `B` bounds the sum of the two projection second moments at
either endpoint. -/
theorem norm_twoTilt_directionalMean_sub_le
    (f g w₀ w₁ : Ω → ℂ) {a M B : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (h₀ : Integrable w₀ μ) (h₁ : Integrable w₁ μ)
    (hf₀ : Integrable (fun x => f x*w₀ x) μ)
    (hf₁ : Integrable (fun x => f x*w₁ x) μ)
    (hn₀ : (∫ x, w₀ x ∂μ) = 1) (hn₁ : (∫ x, w₁ x ∂μ) = 1)
    (hM₀ : (∫ x, ‖w₀ x‖ ∂μ) ≤ M) (hM₁ : (∫ x, ‖w₁ x‖ ∂μ) ≤ M)
    (hB₀i : Integrable (fun x => ‖w₀ x‖*(‖f x‖^2+‖g x‖^2)) μ)
    (hB₁i : Integrable (fun x => ‖w₁ x‖*(‖f x‖^2+‖g x‖^2)) μ)
    (hB₀ : (∫ x, ‖w₀ x‖*(‖f x‖^2+‖g x‖^2) ∂μ) ≤ B)
    (hB₁ : (∫ x, ‖w₁ x‖*(‖f x‖^2+‖g x‖^2) ∂μ) ≤ B)
    (hpoint : ∀ x y,
      ‖w₁ x*w₀ y-w₀ x*w₁ y‖ ≤
        a*((‖w₁ x‖*‖w₀ y‖+‖w₀ x‖*‖w₁ y‖)/2)*‖g x-g y‖) :
    ‖(∫ x, f x*w₁ x ∂μ)-(∫ x, f x*w₀ x ∂μ)‖ ≤ a*M*B := by
  let V (x : Ω) := ‖f x‖^2+‖g x‖^2
  let A (x : Ω) := ‖w₀ x‖
  let C (x : Ω) := ‖w₁ x‖
  let J (q : Ω × Ω) :=
    (f q.1-f q.2)*(w₁ q.1*w₀ q.2-w₀ q.1*w₁ q.2)
  let P₁ (q : Ω × Ω) := (C q.1*V q.1)*A q.2
  let P₂ (q : Ω × Ω) := C q.1*(A q.2*V q.2)
  let P₃ (q : Ω × Ω) := (A q.1*V q.1)*C q.2
  let P₄ (q : Ω × Ω) := A q.1*(C q.2*V q.2)
  have hi₁ : Integrable P₁ (μ.prod μ) := hB₁i.mul_prod h₀.norm
  have hi₂ : Integrable P₂ (μ.prod μ) := h₁.norm.mul_prod hB₀i
  have hi₃ : Integrable P₃ (μ.prod μ) := hB₀i.mul_prod h₁.norm
  have hi₄ : Integrable P₄ (μ.prod μ) := h₀.norm.mul_prod hB₁i
  let P := P₁+P₂+P₃+P₄
  have hi : Integrable P (μ.prod μ) := ((hi₁.add hi₂).add hi₃).add hi₄
  have hsym := (integral_twoTilt_mean_sub_symmetrize f w₀ w₁ h₀ h₁ hf₀ hf₁ hn₀ hn₁).2
  change _ = (∫ x, J x ∂μ.prod μ)/2 at hsym
  have hd (q : Ω × Ω) : ‖J q‖ ≤ (a/2)*P q := by
    dsimp only [J]
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (hpoint q.1 q.2) (norm_nonneg _)).trans ?_
    calc
      _ = (a*((C q.1*A q.2+A q.1*C q.2)/2)) *
          (‖f q.1-f q.2‖*‖g q.1-g q.2‖) := by dsimp only [A,C]; ring
      _ ≤ (a*((C q.1*A q.2+A q.1*C q.2)/2))*(V q.1+V q.2) :=
        mul_le_mul_of_nonneg_left (directional_difference_product_le f g q.1 q.2)
          (by unfold C A; positivity)
      _ = _ := by
        dsimp only [P,P₁,P₂,P₃,P₄,Pi.add_apply]
        ring
  have hP₁ : (∫ q, P₁ q ∂μ.prod μ) ≤ B*M := by
    unfold P₁
    rw [integral_prod_mul (fun x => C x*V x) A]
    exact mul_le_mul hB₁ hM₀ (integral_nonneg fun _ => norm_nonneg _) hB
  have hP₂ : (∫ q, P₂ q ∂μ.prod μ) ≤ M*B := by
    unfold P₂
    rw [integral_prod_mul C (fun x => A x*V x)]
    exact mul_le_mul hM₁ hB₀ (integral_nonneg fun _ => by unfold A V; positivity) hM
  have hP₃ : (∫ q, P₃ q ∂μ.prod μ) ≤ B*M := by
    unfold P₃
    rw [integral_prod_mul (fun x => A x*V x) C]
    exact mul_le_mul hB₀ hM₁ (integral_nonneg fun _ => norm_nonneg _) hB
  have hP₄ : (∫ q, P₄ q ∂μ.prod μ) ≤ M*B := by
    unfold P₄
    rw [integral_prod_mul A (fun x => C x*V x)]
    exact mul_le_mul hM₀ hB₁ (integral_nonneg fun _ => by unfold C V; positivity) hM
  have hP : (∫ q, P q ∂μ.prod μ) ≤ 4*M*B := by
    have h12 : (∫ q, (P₁+P₂) q ∂μ.prod μ) =
        (∫ q, P₁ q ∂μ.prod μ)+(∫ q, P₂ q ∂μ.prod μ) := integral_add hi₁ hi₂
    have h123 : (∫ q, (P₁+P₂+P₃) q ∂μ.prod μ) =
        (∫ q, (P₁+P₂) q ∂μ.prod μ)+(∫ q, P₃ q ∂μ.prod μ) :=
      integral_add (hi₁.add hi₂) hi₃
    have h1234 : (∫ q, P q ∂μ.prod μ) =
        (∫ q, (P₁+P₂+P₃) q ∂μ.prod μ)+(∫ q, P₄ q ∂μ.prod μ) :=
      integral_add ((hi₁.add hi₂).add hi₃) hi₄
    rw [h1234,h123,h12]
    nlinarith only [hP₁,hP₂,hP₃,hP₄]
  rw [hsym,norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
  have hn := norm_integral_le_of_norm_le (hi.const_mul (a/2)) (ae_of_all _ hd)
  rw [integral_const_mul] at hn
  exact hn.trans ((mul_le_mul_of_nonneg_left hP (by positivity)).trans_eq (by ring))

end SqrtDiffusion.Posterior
