import DiffusionLower.Revision20261203.PreprocessingProjectionMinor
import DiffusionLower.Revision20261203.PreprocessingGaussianDensityBound

/-! The actual Gaussian marginal on an injective coordinate list, including
for the singular covariance of a posterior orthogonal projection. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Matrix
open scoped ENNReal RealInnerProductSpace MatrixOrder

namespace DiffusionLower.Revision20261203
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "VI" => EuclideanSpace ℝ I
local notation "VJ" => EuclideanSpace ℝ J

def coordinateRestriction (f : J → I) : VI →L[ℝ] VJ :=
  (EuclideanSpace.basisFun J ℝ).toBasis.constr ℝ (fun j => (EuclideanSpace.basisFun I ℝ) (f j))
    |>.toContinuousLinearMap |>.adjoint

@[simp] theorem coordinateRestriction_apply (f : J → I) (x : VI) (j : J) :
    coordinateRestriction f x j = x (f j) := by
  let e := EuclideanSpace.basisFun J ℝ
  have hX (k : I) : ⟪EuclideanSpace.basisFun I ℝ k,x⟫=x k := by simp [PiLp.inner_apply]
  have hY (y : VJ) : ⟪e j,y⟫=y j := by simp [e,PiLp.inner_apply]
  rw [← hY]
  unfold coordinateRestriction
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪e.toBasis.constr ℝ (fun j => EuclideanSpace.basisFun I ℝ (f j)) (e j),x⟫=_
  rw [← e.coe_toBasis,Module.Basis.constr_basis,hX]

theorem mapped_multivariateGaussian_coordinateRestriction
    (f : J → I) (μ : VI) {S : Matrix I I ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian μ S).map (coordinateRestriction f) =
      multivariateGaussian (coordinateRestriction f μ) (S.submatrix f f) := by
  let R := coordinateRestriction f
  change (multivariateGaussian μ S).map R =
    multivariateGaussian (R μ) (S.submatrix f f)
  apply IsGaussian.ext
  · simp only [id_eq,integral_id_multivariateGaussian]
    rw [ContinuousLinearMap.integral_id_map,integral_id_multivariateGaussian]
    exact IsGaussian.integrable_id
  rw [← ContinuousLinearMap.toBilinForm_inj]
  refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun J ℝ).toBasis fun i j => ?_
  rw [ContinuousLinearMap.toBilinForm_apply,ContinuousLinearMap.toBilinForm_apply,
    covarianceBilin_apply_eq_cov,covariance_map]
  · have hCoord (i : J) : (fun u : VJ => ⟪(EuclideanSpace.basisFun J ℝ).toBasis i,u⟫) ∘ R =
        fun u : VI => u (f i) := by
      ext u
      simp [PiLp.inner_apply,R]
    simp_rw [hCoord,covariance_eval_multivariateGaussian hS,
      covarianceBilin_multivariateGaussian (hS.submatrix f)]
    simp
  all_goals first | exact Measurable.aestronglyMeasurable (by fun_prop) |
    exact IsGaussian.memLp_two_id | fun_prop

variable {m : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin m)

def residualProjectionMatrix (P : V →L[ℝ] V) : Matrix (Fin m) (Fin m) ℝ :=
  (Matrix.toEuclideanCLM (𝕜:=ℝ)).symm P

theorem residualProjectionMatrix_properties (P : V →L[ℝ] V) (hP : GaussianResidualProjection P) :
    (residualProjectionMatrix P).PosSemidef ∧ CFC.sqrt (residualProjectionMatrix P)=residualProjectionMatrix P := by
  let A := residualProjectionMatrix P
  let e := Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=Fin m)
  have hAP : e A=P := e.apply_symm_apply P
  have hPP : P*P=P := by ext x i; exact congrFun (congrArg WithLp.ofLp (hP.idem x)) i
  have hPA : star P=P := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    ext x i
    have hEq : P.adjoint x=P x := by
      apply ext_inner_right ℝ
      intro y
      rw [ContinuousLinearMap.adjoint_inner_left,hP.symmetric]
    exact congrFun (congrArg WithLp.ofLp hEq) i
  have hAA : A*A=A := by
    apply e.injective
    change e (A*A)=e A
    rw [map_mul e,hAP,hPP]
  have hAS : star A=A := by
    apply e.injective
    change e (star A)=e A
    rw [map_star e,hAP,hPA]
  have hApos : A.PosSemidef := by
    have H := Matrix.posSemidef_conjTranspose_mul_self A
    change (star A*A).PosSemidef at H
    rwa [hAS,hAA] at H
  exact ⟨hApos,CFC.sqrt_unique hAA hApos.nonneg⟩

theorem residualProjectionMatrix_charpoly (P : V →L[ℝ] V) (hP : GaussianResidualProjection P) :
    let k := Module.finrank ℝ (LinearMap.range P.toLinearMap)
    (residualProjectionMatrix P).charpoly=(Polynomial.X-1)^k*Polynomial.X^(m-k) := by
  intro k
  have hMat : residualProjectionMatrix P =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin m) ℝ).toBasis P.toLinearMap := rfl
  rw [hMat,LinearMap.charpoly_toMatrix]
  exact gaussian_projection_charpoly P hP

theorem residual_gaussian_multivariateGaussian (P : V →L[ℝ] V)
    (hP : GaussianResidualProjection P) (μ : V) :
    (stdGaussian V).map (fun z : V => μ+P z)=multivariateGaussian μ (residualProjectionMatrix P) := by
  rw [multivariateGaussian,(residualProjectionMatrix_properties P hP).2]
  rw [show Matrix.toEuclideanCLM (𝕜:=ℝ) (residualProjectionMatrix P)=P from
    Matrix.toEuclideanCLM.apply_symm_apply P]

end
end DiffusionLower.Revision20261203
