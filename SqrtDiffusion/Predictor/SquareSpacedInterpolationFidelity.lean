import SqrtDiffusion.Predictor.SquareSpacedInterpolation

/-! Best-error and affine-coordinate formulations of square-spaced causal interpolation. -/
noncomputable section
namespace SqrtDiffusion.Predictor.SquareSpaced
open Finset
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The infimum over all uniform errors achieved by vector polynomials of degree at most r. -/
def bestUniformError (r : ℕ) (g : ℝ → E) : ℝ :=
  sInf {ε : ℝ | ∃ c : Fin (r+1) → E, ∀ x ∈ Set.Icc (-((r : ℝ)^2)) 1,
    ‖g x - vectorPolynomialEval c x‖ ≤ ε}

theorem norm_interpolate_error_le_best {r : ℕ} (g : ℝ → E)
    (hg : ContinuousOn g (Set.Icc (-((r : ℝ)^2)) 1))
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ‖interpolate (fun j => g (@node r j)) θ - g θ‖ ≤ 21 * bestUniformError r g := by
  let errs : Set ℝ := {ε : ℝ | ∃ c : Fin (r+1) → E, ∀ x ∈ Set.Icc (-((r : ℝ)^2)) 1,
    ‖g x - vectorPolynomialEval c x‖ ≤ ε}
  have hzero : (0 : ℝ) ∈ Set.Icc (-((r : ℝ)^2)) 1 := ⟨by nlinarith, by norm_num⟩
  obtain ⟨z, _, hz⟩ := (isCompact_Icc (a := -((r : ℝ)^2)) (b := 1)).exists_isMaxOn
    ⟨0, hzero⟩ hg.norm
  have hne : errs.Nonempty := by
    refine ⟨‖g z‖, (fun _ => 0), ?_⟩
    intro x hx
    simpa [vectorPolynomialEval] using hz hx
  have he : ‖interpolate (fun j => g (@node r j)) θ - g θ‖ / 21 ≤ sInf errs := by
    apply le_csInf hne
    rintro ε ⟨c, hc⟩
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 21)).2
    simpa [mul_comm] using norm_interpolate_error_le_of_polynomial g c hθ0 hθ1 hc
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 21)).1 he |>.trans_eq (mul_comm _ _)

/-- The scalar weights are unchanged after translating and rescaling both nodes and evaluation. -/
theorem weight_affine {r : ℕ} (j : Fin (r+1)) (a b θ : ℝ) (hb : b ≠ 0) :
    lagrangeWeight (fun k => a + b * node k) j (a+b*θ) =
      lagrangeWeight (@node r) j θ := by
  unfold lagrangeWeight Lagrange.basis
  rw [Polynomial.eval_prod, Polynomial.eval_prod]
  apply prod_congr rfl
  intro k _
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X]
  rw [show a + b*node j - (a + b*node k) = b*(node j-node k) by ring,
      show a + b*θ - (a + b*node k) = b*(θ-node k) by ring,
      mul_inv_rev]
  rw [show (node j - node k)⁻¹ * b⁻¹ * (b * (θ - node k)) =
       b⁻¹*b*((node j-node k)⁻¹*(θ-node k)) by ring,
      inv_mul_cancel₀ hb, one_mul]

theorem interpolate_affine {r : ℕ} (y : Fin (r+1) → E) (a b θ : ℝ) (hb : b ≠ 0) :
    vectorInterpolate (fun k => a + b * node k) y (a+b*θ) = interpolate y θ := by
  simp only [interpolate, vectorInterpolate, weight_affine _ _ _ _ hb]

end SqrtDiffusion.Predictor.SquareSpaced
