import SqrtDiffusion.Tests.GaussianQuadraticConcentration
import SqrtDiffusion.Posterior.GaussianAnchoredLinearization

/-! # Actual PSD Gaussian probe geometry for the joint moment and trace event -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SqrtDiffusion.Tests
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

omit [DecidableEq ι] in
/-- Actual matrix operator norm is bounded by actual Frobenius norm. -/
theorem gaussianMatrix_operatorNorm_le_frobenius (A : Matrix ι ι ℝ) :
    ‖Posterior.gaussianMatrixLinearMap (ι := ι) A‖ ≤ Real.sqrt (Posterior.frobeniusSq (ι := ι) A) := by
  exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    (Posterior.norm_gaussianMatrixLinearMap_le_frobenius A)

/-- Nonnegative PSD eigenvalues give Frobenius norm at most trace. -/
theorem psd_frobenius_le_trace (A : Matrix ι ι ℝ) (hA : A.PosSemidef) :
    Real.sqrt (Posterior.frobeniusSq (ι := ι) A) ≤ Matrix.trace A := by
  rw [frobeniusSq_eq_sum_eigenvalues_sq A hA.isHermitian, hA.isHermitian.trace_eq_sum_eigenvalues]
  have hn : 0 ≤ ∑ i, hA.isHermitian.eigenvalues i := Finset.sum_nonneg (fun i _ => hA.eigenvalues_nonneg i)
  apply (Real.sqrt_le_iff).mpr
  exact ⟨hn, Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => hA.eigenvalues_nonneg i)⟩

omit [DecidableEq ι] in
/-- Actual CLM composition agrees with actual matrix multiplication. -/
theorem gaussianMatrixLinearMap_mul (A B : Matrix ι ι ℝ) (g : E) :
    Posterior.gaussianMatrixLinearMap (ι := ι) (A * B) g =
      Posterior.gaussianMatrixLinearMap (ι := ι) A (Posterior.gaussianMatrixLinearMap (ι := ι) B g) := by
  simp only [gaussianMatrixLinearMap_eq_mulVec, Matrix.mulVec_mulVec]

omit [DecidableEq ι] in
/-- The actual Hermitian matrix map is symmetric for the Euclidean inner product. -/
theorem gaussianMatrixLinearMap_inner_symmetric (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (g h : E) :
    ⟪g, Posterior.gaussianMatrixLinearMap (ι := ι) A h⟫ = ⟪Posterior.gaussianMatrixLinearMap (ι := ι) A g, h⟫ := by
  have hs : A.transpose = A := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  rw [gaussianMatrixLinearMap_eq_mulVec, gaussianMatrixLinearMap_eq_mulVec,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change dotProduct (Matrix.mulVec A (h : ι → ℝ)) (g : ι → ℝ) =
    dotProduct (h : ι → ℝ) (Matrix.mulVec A (g : ι → ℝ))
  rw [dotProduct_comm (Matrix.mulVec A (h : ι → ℝ)) (g : ι → ℝ)]
  simpa only [hs] using Matrix.dotProduct_transpose_mulVec A (g : ι → ℝ) (h : ι → ℝ)

/-- The source squared-matrix quadratic is exactly the norm of the actual matrix probe. -/
theorem gaussianMatrix_square_quadratic (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (g : E) :
    ⟪g, Posterior.gaussianMatrixLinearMap (ι := ι) (A ^ 2 : Matrix ι ι ℝ) g⟫ = ‖Posterior.gaussianMatrixLinearMap (ι := ι) A g‖ ^ 2 := by
  rw [show A ^ 2 = A * A from pow_two A, gaussianMatrixLinearMap_mul A A g, gaussianMatrixLinearMap_inner_symmetric A hA,
    real_inner_self_eq_norm_sq]

/-- True squared-matrix trace is the true Frobenius square. -/
theorem trace_matrix_square_eq_frobeniusSq (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    Matrix.trace (A ^ 2 : Matrix ι ι ℝ) = Posterior.frobeniusSq (ι := ι) A := by
  have hs (i j : ι) : A j i = A i j := by
    have hh := congrArg (fun B : Matrix ι ι ℝ => B i j) hA.eq
    simpa using hh
  rw [show A ^ 2 = A * A from pow_two A]
  change (∑ i, ∑ j, A i j * A j i) = ∑ i, ∑ j, A i j ^ 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs i j, pow_two]

/-- Actual square PSD Frobenius parameter is at most the original Frobenius square. -/
theorem psd_square_frobenius_le (A : Matrix ι ι ℝ) (hA : A.PosSemidef) :
    Real.sqrt (Posterior.frobeniusSq (ι := ι) (A ^ 2 : Matrix ι ι ℝ)) ≤ Posterior.frobeniusSq (ι := ι) A := by
  simpa only [trace_matrix_square_eq_frobeniusSq A hA.isHermitian] using psd_frobenius_le_trace (A ^ 2 : Matrix ι ι ℝ) (hA.pow 2)

/-- Actual square PSD operator parameter is at most the original Frobenius square. -/
theorem psd_square_operatorNorm_le (A : Matrix ι ι ℝ) (hA : A.PosSemidef) :
    ‖Posterior.gaussianMatrixLinearMap (ι := ι) (A ^ 2 : Matrix ι ι ℝ)‖ ≤ Posterior.frobeniusSq (ι := ι) A :=
  (gaussianMatrix_operatorNorm_le_frobenius (A ^ 2 : Matrix ι ι ℝ)).trans (psd_square_frobenius_le A hA)

end SqrtDiffusion.Tests
