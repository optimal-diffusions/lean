import SqrtDiffusion.Posterior.PositiveSecondMoment
import SqrtDiffusion.Posterior.OperatorTraceFrobenius
import Mathlib.Analysis.Matrix.Normed

/-! # Exact complex Frobenius matrix interface for analytic derivative fields

The norm is the unnormalized Euclidean norm of entries. The multiplication
bound uses the existing Mathlib Frobenius norm, with exact norm identification.
-/
noncomputable section
namespace SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]

/-- Matrix multiplication is dimension-free in the exact complex Frobenius norm. -/
theorem complexFrobeniusNorm_mul (A B : Matrix ι ι ℂ) :
    complexFrobeniusNorm (A*B)≤complexFrobeniusNorm A*complexFrobeniusNorm B := by
  let := Matrix.frobeniusNormedAddCommGroup (α := ℂ) (m := ι) (n := ι)
  have he (M : Matrix ι ι ℂ) : complexFrobeniusNorm M=‖M‖ := by
    change Real.sqrt (∑ i, ∑ j, ‖M i j‖^2)=‖M‖
    rw [Matrix.frobenius_norm_def]
    simp only [Real.rpow_two,Real.sqrt_eq_rpow]
  simpa only [← he] using Matrix.frobenius_norm_mul A B

/-- Exact Frobenius estimate for the centered Euler derivative matrix, preserving product order. -/
theorem complexFrobeniusNorm_eulerDerivative_le (C Cs : Matrix ι ι ℂ) (v : ℂ) :
    complexFrobeniusNorm (fun i j => C i j+(v-1)*(C*Cs) i j-v*Cs i j)≤
      complexFrobeniusNorm C+‖v-1‖*(complexFrobeniusNorm C*complexFrobeniusNorm Cs)+
        ‖v‖*complexFrobeniusNorm Cs := by
  calc
    _ ≤ (complexFrobeniusNorm C+complexFrobeniusNorm (fun i j => (v-1)*(C*Cs) i j))+
        complexFrobeniusNorm (fun i j => v*Cs i j) :=
      (complexFrobeniusNorm_sub_le
        (fun i j => C i j+(v-1)*(C*Cs) i j) (fun i j => v*Cs i j)).trans
        (add_le_add (complexFrobeniusNorm_add_le (fun i j => C i j)
          (fun i j => (v-1)*(C*Cs) i j)) le_rfl)
    _ = complexFrobeniusNorm C+‖v-1‖*complexFrobeniusNorm (C*Cs)+‖v‖*complexFrobeniusNorm Cs := by
      rw [complexFrobeniusNorm_const_mul (v-1) (fun i j => (C*Cs) i j),
        complexFrobeniusNorm_const_mul v (fun i j => Cs i j)]
    _ ≤ _ := add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (complexFrobeniusNorm_mul C Cs) (norm_nonneg (v-1)))) le_rfl

/-- Flattening complex matrix entries is a continuous complex-linear map. -/
def complexMatrixEuclideanCLM : (ι → ι → ℂ) →L[ℂ] EuclideanSpace ℂ (ι × ι) :=
  LinearMap.toContinuousLinearMap
    { toFun := complexMatrixEuclidean
      map_add' := by intro A B; ext p; rfl
      map_smul' := by intro a A; ext p; rfl }

@[simp] theorem complexMatrixEuclideanCLM_apply (A : ι → ι → ℂ) :
    complexMatrixEuclideanCLM A=complexMatrixEuclidean A := rfl

variable [DecidableEq ι]

/-- The actual real derivative matrix embeds linearly into the complex entry Hilbert space. -/
def clmComplexEuclidean :
    (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) →ₗ[ℝ] EuclideanSpace ℂ (ι × ι) where
  toFun D := complexMatrixEuclidean (fun i j => (clmMatrix D i j : ℂ))
  map_add' := by
    intro A B
    ext p
    simp [complexMatrixEuclidean,clmMatrix_add]
  map_smul' := by
    intro a A
    ext p
    simp [complexMatrixEuclidean,clmMatrix_smul]

/-- No norm-equivalence or ambient-dimension constant enters this derivative embedding. -/
theorem norm_clmComplexEuclidean (D : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    ‖clmComplexEuclidean D‖=Real.sqrt (clmFrobeniusSq D) := by
  change ‖complexMatrixEuclidean (fun i j => (clmMatrix D i j : ℂ))‖=_
  rw [← complexFrobeniusNorm_eq_euclideanNorm]
  simp only [complexFrobeniusNorm,complexFrobeniusSq,clmFrobeniusSq,frobeniusSq,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]

end SqrtDiffusion.Posterior
