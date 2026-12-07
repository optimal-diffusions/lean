import SqrtDiffusion.Tests.GaussianDiagonalConcentration
import SqrtDiffusion.Posterior.GaussianLinearMoments
import Mathlib.Analysis.Matrix.PosDef

/-! # Actual spectral coordinates of real Gaussian matrix quadratic forms -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SqrtDiffusion.Tests
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

omit [DecidableEq ι] in
/-- The repository's continuous matrix map is actual matrix multiplication. -/
theorem gaussianMatrixLinearMap_eq_mulVec (B : Matrix ι ι ℝ) (g : E) :
    Posterior.gaussianMatrixLinearMap B g = WithLp.toLp 2 (Matrix.mulVec B (g : ι → ℝ)) := by
  ext i
  rw [Posterior.gaussianMatrixLinearMap_apply (ι := ι) B g i]
  simp [PiLp.inner_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- The actual orthonormal eigenvectors diagonalize the actual continuous map. -/
theorem gaussianMatrixLinearMap_eigenvector (B : Matrix ι ι ℝ) (hB : B.IsHermitian) (i : ι) :
    Posterior.gaussianMatrixLinearMap B (hB.eigenvectorBasis i) =
      hB.eigenvalues i • hB.eigenvectorBasis i := by
  rw [gaussianMatrixLinearMap_eq_mulVec, hB.mulVec_eigenvectorBasis]
  rfl

/-- Actual action after the orthonormal coordinate change, including empty spaces. -/
theorem gaussianMatrixLinearMap_spectral_repr (B : Matrix ι ι ℝ) (hB : B.IsHermitian) (g : E) :
    hB.eigenvectorBasis.repr (Posterior.gaussianMatrixLinearMap B g) =
      WithLp.toLp 2 (fun i => hB.eigenvalues i * (hB.eigenvectorBasis.repr g) i) := by
  nth_rw 1 [← hB.eigenvectorBasis.sum_repr g]
  simp only [map_sum, map_smul, gaussianMatrixLinearMap_eigenvector, smul_smul]
  ext i
  simp [hB.eigenvectorBasis.repr_self, Pi.single_apply, mul_comm]

/-- The exact centered quadratic is the actual diagonal form in eigenbasis coordinates. -/
theorem gaussian_quadratic_eq_diagonal (B : Matrix ι ι ℝ) (hB : B.IsHermitian) (g : E) :
    ⟪g, Posterior.gaussianMatrixLinearMap B g⟫ - Matrix.trace B =
      diagonalCenteredQuadratic hB.eigenvalues (hB.eigenvectorBasis.repr g) := by
  rw [← hB.eigenvectorBasis.repr.inner_map_map g (Posterior.gaussianMatrixLinearMap B g),
    gaussianMatrixLinearMap_spectral_repr, hB.trace_eq_sum_eigenvalues]
  simp only [PiLp.inner_apply, diagonalCenteredQuadratic, RCLike.inner_apply, conj_trivial]
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Each actual nonnegative eigenvalue is bounded by the actual continuous operator norm. -/
theorem psd_eigenvalue_le_operatorNorm (B : Matrix ι ι ℝ) (hB : B.PosSemidef) (i : ι) :
    hB.isHermitian.eigenvalues i ≤ ‖Posterior.gaussianMatrixLinearMap B‖ := by
  have h := (Posterior.gaussianMatrixLinearMap B).le_opNorm (hB.isHermitian.eigenvectorBasis i)
  rw [gaussianMatrixLinearMap_eigenvector, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (hB.eigenvalues_nonneg i), hB.isHermitian.eigenvectorBasis.orthonormal.norm_eq_one] at h
  simpa using h

/-- Actual spectral squared norm, used to identify the Frobenius parameter by integration. -/
theorem gaussianMatrixLinearMap_spectral_norm_sq (B : Matrix ι ι ℝ) (hB : B.IsHermitian) (g : E) :
    ‖Posterior.gaussianMatrixLinearMap B g‖ ^ 2 =
      ∑ i, hB.eigenvalues i ^ 2 * (hB.eigenvectorBasis.repr g i) ^ 2 := by
  rw [← hB.eigenvectorBasis.repr.norm_map, gaussianMatrixLinearMap_spectral_repr,
    EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  change (hB.eigenvalues i * hB.eigenvectorBasis.repr g i) ^ 2 = _
  ring

/-- The actual Frobenius square equals the sum of squared eigenvalues. -/
theorem frobeniusSq_eq_sum_eigenvalues_sq (B : Matrix ι ι ℝ) (hB : B.IsHermitian) :
    Posterior.frobeniusSq B = ∑ i, hB.eigenvalues i ^ 2 := by
  rw [← Posterior.integral_norm_sq_gaussianMatrixLinearMap (ι := ι) B]
  simp_rw [gaussianMatrixLinearMap_spectral_norm_sq B hB]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul]
    have hi := Posterior.integral_inner_mul_inner_stdGaussian (hB.eigenvectorBasis i) (hB.eigenvectorBasis i)
    simp only [hB.eigenvectorBasis.repr_apply_apply, pow_two]
    rw [hi, real_inner_self_eq_norm_sq, hB.eigenvectorBasis.orthonormal.norm_eq_one]
    simp
  · intro i _
    have hi : MemLp (fun g : E => ⟪hB.eigenvectorBasis i, g⟫) 2 (stdGaussian E) :=
      (IsGaussian.memLp_two_id (μ := stdGaussian E)).const_inner _
    simpa only [hB.eigenvectorBasis.repr_apply_apply] using
      ((memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp hi).const_mul (hB.eigenvalues i ^ 2)

/-- The actual Gaussian coordinate rotation preserves the actual law. -/
theorem gaussian_eigenbasis_map (B : Matrix ι ι ℝ) (hB : B.IsHermitian) :
    (stdGaussian E).map hB.eigenvectorBasis.repr = stdGaussian E :=
  stdGaussian_map hB.eigenvectorBasis.repr

end SqrtDiffusion.Tests
