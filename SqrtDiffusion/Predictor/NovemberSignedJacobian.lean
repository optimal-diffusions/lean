import SqrtDiffusion.Predictor.NovemberSignedPicardMap
import SqrtDiffusion.Predictor.NovemberRealStartFrobenius
import SqrtDiffusion.Predictor.NovemberLogDet

/-! The actual signed Picard Jacobian has a dimension-free determinant
remainder, with the exact linear term retained for cancellation. -/
noncomputable section
open MeasureTheory SqrtDiffusion.Posterior
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "CF" => EuclideanSpace ℂ ι

def realStartJacobianMatrix (D : E →L[ℝ] E) : Matrix ι ι ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis
    (EuclideanSpace.basisFun ι ℝ).toBasis D.toLinearMap

theorem realStartJacobianMatrix_apply (D : E →L[ℝ] E) (i j : ι) :
    realStartJacobianMatrix D i j = D (EuclideanSpace.basisFun ι ℝ j) i := by
  rw [realStartJacobianMatrix,LinearMap.toMatrix_apply]
  exact EuclideanSpace.basisFun_repr (𝕜 := ℝ) (ι := ι) (D (EuclideanSpace.basisFun ι ℝ j)) i

theorem realStartJacobianMatrix_det (D : E →L[ℝ] E) :
    (realStartJacobianMatrix D).det = D.det :=
  LinearMap.det_toMatrix _ _

theorem realStartJacobianMatrix_frobenius (D : E →L[ℝ] E) :
    Real.sqrt (frobeniusSq (realStartJacobianMatrix D)) =
      startFrobenius (startComplexification.comp D) := by
  have hs : startFrobenius (startComplexification.comp D)^2 =
      frobeniusSq (realStartJacobianMatrix D) := by
    unfold frobeniusSq
    rw [startFrobenius_sq,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    change ‖realEuclideanComplexification (D (EuclideanSpace.basisFun ι ℝ j))‖^2 =
      ∑ i, (realStartJacobianMatrix D i j)^2
    simp only [LinearIsometry.norm_map,EuclideanSpace.real_norm_sq_eq,realStartJacobianMatrix_apply]
  rw [← hs,Real.sqrt_sq (startFrobenius_nonneg _)]

omit [DecidableEq ι] in
private theorem signedColumnNorm_le (σ : ℝ) (hσ : |σ| ≤ 1) :
    ‖(startComplexification (ι := ι)).comp (picardSignedPart σ)‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro u
  change ‖realEuclideanComplexification (picardSignedPart σ u)‖ ≤ _
  exact (realEuclideanComplexification.norm_map _).trans_le (norm_picardSignedPart_le σ hσ u)

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- Frobenius of the true Jacobian increment, not a dimension times an
operator estimate. -/
theorem signedPicardJacobian_frobenius_le (s : ℝ) (t : ℂ) (σ drift pert : ℝ)
    (n : ℕ) (z : E) (hp : MemLp id 2 prior) (hσ : |σ| ≤ 1)
    {D : E →L[ℝ] CF} (hP : HasFDerivAt (fun x => centeredPicardIterate prior s x n t) D z) :
    let J := fderiv ℝ (signedPicardStartMap prior s t σ drift pert n) z
    Real.sqrt (frobeniusSq (realStartJacobianMatrix (J-ContinuousLinearMap.id ℝ E))) ≤
      |drift| * Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) +
        |pert| * 2*‖Complex.exp t‖*startFrobenius D := by
  dsimp only
  rw [(hasFDerivAt_signedPicardStartMap prior s t σ drift pert n z hp hP).fderiv,
    realStartJacobianMatrix_frobenius]
  let I := ContinuousLinearMap.id ℝ E
  let C := Channel.posteriorCovariance prior s z
  let S := picardSignedPart (ι := ι) σ
  let B := startComplexification (ι := ι)
  let A := Complex.exp t • D
  have hJ : B.comp (I+drift • C+pert • S.comp A-I) =
      (↑drift:ℂ) • (B.comp C) + (↑pert:ℂ) • ((B.comp S).comp A) := by
    have hc (r : ℝ) (u : CF) : (r:ℂ) • u = r • u := algebraMap_smul ℂ r u
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.comp_apply,sub_apply,add_apply,smul_apply,map_add,map_sub,map_smul,hc]
    abel
  change startFrobenius (B.comp (I+drift • C+pert • S.comp A-I)) ≤ _
  rw [hJ]
  refine (startFrobenius_add_le _ _).trans ?_
  rw [startFrobenius_smul,startFrobenius_smul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,
    show startFrobenius (B.comp C) = Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z))
      from startFrobenius_posteriorCovariance prior s z]
  apply add_le_add le_rfl
  have h := (startFrobenius_comp_le (B.comp S) A).trans
    (mul_le_mul_of_nonneg_right (signedColumnNorm_le σ hσ) (startFrobenius_nonneg _))
  unfold A at h
  rw [startFrobenius_smul] at h
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)

/-- On the radius required by the signed Gaussian transport, the true
Jacobian has nonzero absolute determinant and the stated quadratic
remainder, for either sign. -/
theorem abs_logDet_signedPicardJacobian_le
    (s : ℝ) (t : ℂ) (σ drift pert : ℝ) (n : ℕ) (z : E)
    (hp : MemLp id 2 prior) (hσ : |σ| ≤ 1)
    {D : E →L[ℝ] CF} (hP : HasFDerivAt (fun x => centeredPicardIterate prior s x n t) D z)
    (hSmall : |drift| * Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) +
      |pert| * 2*‖Complex.exp t‖*startFrobenius D ≤ 1/5) :
    let J := fderiv ℝ (signedPicardStartMap prior s t σ drift pert n) z
    let M := realStartJacobianMatrix (J-ContinuousLinearMap.id ℝ E)
    0 < |J.det| ∧ |Real.log |J.det| - M.trace| ≤ 6*frobeniusSq M := by
  dsimp only
  let J := fderiv ℝ (signedPicardStartMap prior s t σ drift pert n) z
  let M := realStartJacobianMatrix (J-ContinuousLinearMap.id ℝ E)
  have hF : Real.sqrt (frobeniusSq M) ≤ 1/5 :=
    (signedPicardJacobian_frobenius_le prior s t σ drift pert n z hp hσ hP).trans hSmall
  have hMatrix : 1+M = realStartJacobianMatrix J := by
    ext i j
    simp only [Matrix.add_apply,M,realStartJacobianMatrix_apply,sub_apply,PiLp.sub_apply]
    change (1 : Matrix ι ι ℝ) i j +
      ((J (EuclideanSpace.basisFun ι ℝ j)) i-(EuclideanSpace.basisFun ι ℝ j) i) =
        (J (EuclideanSpace.basisFun ι ℝ j)) i
    have hb : EuclideanSpace.basisFun ι ℝ j i = (1 : Matrix ι ι ℝ) i j := by
      by_cases hij : i = j <;> simp [EuclideanSpace.basisFun_apply,Matrix.one_apply,hij]
    rw [hb]
    ring
  have h := abs_logAbsDet_one_add_sub_trace_le M hF
  rw [hMatrix,realStartJacobianMatrix_det] at h
  exact h

end SqrtDiffusion.Predictor.NovemberCausal
