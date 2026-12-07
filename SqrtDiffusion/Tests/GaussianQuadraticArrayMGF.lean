import SqrtDiffusion.Tests.GaussianQuadraticSpectrum

/-! # Actual independent Gaussian probe-array quadratic MGFs -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SqrtDiffusion.Tests
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Actual centered empirical quadratic, with no conclusion fields. -/
def gaussianArrayCenteredQuadratic (B : Matrix ι ι ℝ) (N : ℕ) (g : Fin N → E) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j, (⟪g j, Posterior.gaussianMatrixLinearMap B (g j)⟫ - Matrix.trace B)

omit [DecidableEq ι] in
theorem measurable_gaussianArrayCenteredQuadratic (B : Matrix ι ι ℝ) (N : ℕ) :
    Measurable (gaussianArrayCenteredQuadratic B N) := by
  unfold gaussianArrayCenteredQuadratic
  fun_prop

/-- Exact actual matrix MGF, proved by its genuine Gaussian coordinate rotation. -/
theorem integral_exp_gaussian_quadratic (B : Matrix ι ι ℝ) (hB : B.IsHermitian) (θ : ℝ)
    (hθ : ∀ i, θ * hB.eigenvalues i < 1 / 2) :
    (∫ g : E, Real.exp (θ * (⟪g, Posterior.gaussianMatrixLinearMap B g⟫ - Matrix.trace B))
      ∂stdGaussian E) = ∏ i, Real.exp (-θ * hB.eigenvalues i) /
        Real.sqrt (1 - 2 * θ * hB.eigenvalues i) := by
  simp_rw [gaussian_quadratic_eq_diagonal B hB]
  rw [← integral_map (hB.eigenvectorBasis.repr.continuous.measurable.aemeasurable)
    (show AEStronglyMeasurable (fun g => Real.exp (θ * diagonalCenteredQuadratic hB.eigenvalues g)) _ from
      ((measurable_diagonalCenteredQuadratic hB.eigenvalues).const_mul θ |>.exp).aestronglyMeasurable),
    gaussian_eigenbasis_map]
  exact integral_exp_diagonalCenteredQuadratic hB.eigenvalues θ hθ

/-- Exact product MGF under the actual independent finite probe-array law. -/
theorem integral_exp_gaussianArrayCenteredQuadratic (B : Matrix ι ι ℝ) (hB : B.IsHermitian)
    (N : ℕ) (θ : ℝ) (hθ : ∀ i, (θ / N) * hB.eigenvalues i < 1 / 2) :
    (∫ g, Real.exp (θ * gaussianArrayCenteredQuadratic B N g)
      ∂Measure.pi (fun _ : Fin N => stdGaussian E)) =
      (∏ i, Real.exp (-(θ / N) * hB.eigenvalues i) /
        Real.sqrt (1 - 2 * (θ / N) * hB.eigenvalues i)) ^ N := by
  simp only [gaussianArrayCenteredQuadratic, ← mul_assoc, Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun (_ : Fin N) (g : E) => Real.exp
    (θ * (N : ℝ)⁻¹ * (⟪g, Posterior.gaussianMatrixLinearMap B g⟫ - Matrix.trace B)))]
  simp_rw [show θ * (N : ℝ)⁻¹ = θ / N from div_eq_mul_inv _ _ |>.symm,
    integral_exp_gaussian_quadratic B hB _ hθ]
  simp [div_pow]

/-- Genuine integrability derived from the positive finite exact product. -/
theorem integrable_exp_gaussianArrayCenteredQuadratic (B : Matrix ι ι ℝ) (hB : B.IsHermitian)
    (N : ℕ) (θ : ℝ) (hθ : ∀ i, (θ / N) * hB.eigenvalues i < 1 / 2) :
    Integrable (fun g => Real.exp (θ * gaussianArrayCenteredQuadratic B N g))
      (Measure.pi (fun _ : Fin N => stdGaussian E)) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_exp_gaussianArrayCenteredQuadratic B hB N θ hθ]
  apply (pow_pos (Finset.prod_pos ?_) N).ne'
  intro i _
  exact div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by linarith [hθ i]))

/-- Sharp upper actual array MGF with true covariance operator and Frobenius parameters. -/
theorem integral_exp_gaussianArrayCenteredQuadratic_upper (B : Matrix ι ι ℝ) (hB : B.PosSemidef)
    (N : ℕ) (hN : 0 < N) (θ : ℝ) (hθ : 0 ≤ θ)
    (hsmall : 2 * θ * (‖Posterior.gaussianMatrixLinearMap B‖ / N) < 1) :
    (∫ g, Real.exp (θ * gaussianArrayCenteredQuadratic B N g)
      ∂Measure.pi (fun _ : Fin N => stdGaussian E)) ≤
      Real.exp (θ ^ 2 * (Posterior.frobeniusSq B / N) /
        (1 - 2 * θ * (‖Posterior.gaussianMatrixLinearMap B‖ / N))) := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hs : 2 * (θ / N) * ‖Posterior.gaussianMatrixLinearMap B‖ < 1 := by
    convert hsmall using 1
    ring
  have hc (i : ι) : (θ / N) * hB.isHermitian.eigenvalues i < 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left (psd_eigenvalue_le_operatorNorm B hB i) (div_nonneg hθ hn.le)
    linarith
  rw [integral_exp_gaussianArrayCenteredQuadratic B hB.isHermitian N θ hc]
  have hm := integral_exp_diagonalCenteredQuadratic_upper hB.isHermitian.eigenvalues (θ / N)
    ‖Posterior.gaussianMatrixLinearMap B‖ (hB.eigenvalues_nonneg)
    (psd_eigenvalue_le_operatorNorm B hB) (div_nonneg hθ hn.le) hs
  rw [integral_exp_diagonalCenteredQuadratic hB.isHermitian.eigenvalues (θ / N) hc,
    ← frobeniusSq_eq_sum_eigenvalues_sq B hB.isHermitian] at hm
  apply (pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => (div_pos (Real.exp_pos _)
    (Real.sqrt_pos.mpr (by linarith [hc i]))).le)) hm N).trans_eq
  rw [← Real.exp_nat_mul]
  congr 1
  field_simp

/-- Sharp lower actual array MGF; PSD and a positive probe count suffice for every θ≥0. -/
theorem integral_exp_neg_gaussianArrayCenteredQuadratic_upper (B : Matrix ι ι ℝ) (hB : B.PosSemidef)
    (N : ℕ) (hN : 0 < N) (θ : ℝ) (hθ : 0 ≤ θ) :
    (∫ g, Real.exp (-θ * gaussianArrayCenteredQuadratic B N g)
      ∂Measure.pi (fun _ : Fin N => stdGaussian E)) ≤
      Real.exp (θ ^ 2 * (Posterior.frobeniusSq B / N)) := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hc (i : ι) : (-θ / N) * hB.isHermitian.eigenvalues i < 1 / 2 := by
    have hh := mul_nonneg (div_nonneg hθ hn.le) (hB.eigenvalues_nonneg i)
    rw [neg_div, neg_mul]
    linarith
  rw [integral_exp_gaussianArrayCenteredQuadratic B hB.isHermitian N (-θ) hc]
  have hm := integral_exp_neg_diagonalCenteredQuadratic_upper hB.isHermitian.eigenvalues (θ / N)
    hB.eigenvalues_nonneg (div_nonneg hθ hn.le)
  rw [integral_exp_diagonalCenteredQuadratic hB.isHermitian.eigenvalues (-(θ / N))
    (by simpa only [neg_div] using hc), ← frobeniusSq_eq_sum_eigenvalues_sq B hB.isHermitian] at hm
  rw [show -(θ / (N : ℝ)) = (-θ) / (N : ℝ) by ring] at hm
  apply (pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => (div_pos (Real.exp_pos _)
    (Real.sqrt_pos.mpr (by linarith [hc i]))).le)) hm N).trans_eq
  rw [← Real.exp_nat_mul]
  congr 1
  field_simp

end SqrtDiffusion.Tests
