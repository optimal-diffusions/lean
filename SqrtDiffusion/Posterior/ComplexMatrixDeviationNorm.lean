import SqrtDiffusion.Posterior.ComplexMatrixProductNorm

/-! # Dimension-free derivative product bound using deviation from identity -/
noncomputable section
namespace SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem complexMatrixEuclidean_one :
    complexMatrixEuclidean (1 : Matrix ι ι ℂ)=clmComplexEuclidean (ContinuousLinearMap.id ℝ _) := by
  ext ij
  simp only [complexMatrixEuclidean,clmComplexEuclidean,clmMatrix_id,Matrix.one_apply,LinearMap.coe_mk,AddHom.coe_mk]
  split_ifs <;> norm_num

theorem complexFrobeniusNorm_unflatten_sub_one (A : EuclideanSpace ℂ (ι×ι)) :
    complexFrobeniusNorm (fun i j => (A (i,j) : ℂ) - (1:Matrix ι ι ℂ) i j)=
      ‖A-clmComplexEuclidean (ContinuousLinearMap.id ℝ _)‖ := by
  rw [complexFrobeniusNorm_eq_euclideanNorm,← complexMatrixEuclidean_one]
  congr 1

/-- No bound on the Frobenius norm of the identity is used. -/
theorem complexFrobeniusNorm_fieldDerivative_le (C A Cs : Matrix ι ι ℂ) (v : ℂ) :
    complexFrobeniusNorm (C*A-v • Cs)≤
      complexFrobeniusNorm C+complexFrobeniusNorm C*complexFrobeniusNorm (A-1)+
        ‖v‖*complexFrobeniusNorm Cs := by
  have he : C*A=C+C*(A-1) := by rw [Matrix.mul_sub,Matrix.mul_one]; abel
  rw [he]
  calc
    _ ≤ (complexFrobeniusNorm C+complexFrobeniusNorm (C*(A-1)))+
        complexFrobeniusNorm (v • Cs) :=
      (complexFrobeniusNorm_sub_le _ _).trans
        (add_le_add (complexFrobeniusNorm_add_le _ _) le_rfl)
    _ ≤ _ := by
      have hs : complexFrobeniusNorm (v • Cs)=‖v‖*complexFrobeniusNorm Cs :=
        complexFrobeniusNorm_const_mul v Cs
      rw [hs]
      exact add_le_add (add_le_add le_rfl (complexFrobeniusNorm_mul C (A-1))) le_rfl

end SqrtDiffusion.Posterior
