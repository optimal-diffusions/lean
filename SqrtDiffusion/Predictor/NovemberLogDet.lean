import SqrtDiffusion.Posterior.GaussianParityBounds
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Scalar and symmetric spectral logarithm remainder estimates used by the
finite-iterate Gaussian transport. -/
noncomputable section
open scoped BigOperators
open Matrix
namespace SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Posterior

theorem log_one_add_remainder_le (x : ℝ) (hx : -(1/2:ℝ) ≤ x) :
    0 ≤ x-Real.log (1+x) ∧ x-Real.log (1+x) ≤ 2*x^2 := by
  have hp : 0 < 1+x := by linarith
  have hl := Real.log_le_sub_one_of_pos hp
  have hu := Real.one_sub_inv_le_log_of_pos hp
  refine ⟨by linarith,?_⟩
  have he : x-(1-(1+x)⁻¹) = x^2/(1+x) := by
    field_simp; ring
  calc
    _ ≤ x-(1-(1+x)⁻¹) := sub_le_sub_left hu _
    _ = x^2/(1+x) := he
    _ ≤ _ := (div_le_iff₀ hp).2 (by
      have hm := mul_nonneg (sq_nonneg x) (show 0 ≤ 1+2*x by linarith)
      nlinarith only [hm])

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem det_conj_unitary_real (U : Matrix.unitaryGroup ι ℝ) (A : Matrix ι ι ℝ) :
    (Unitary.conjStarAlgAut ℝ _ U A).det = A.det := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul]
  have h := congrArg Matrix.det (Unitary.coe_star_mul_self U)
  rw [Matrix.det_mul, Matrix.det_one] at h
  linear_combination A.det*h

private theorem trace_conj_unitary_real (U : Matrix.unitaryGroup ι ℝ) (A : Matrix ι ι ℝ) :
    (Unitary.conjStarAlgAut ℝ _ U A).trace = A.trace := by
  rw [Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,one_mul]

private theorem real_eigenvectors_diag (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    A = Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary (Matrix.diagonal hA.eigenvalues) := by
  simpa [Function.comp_def] using hA.spectral_theorem

theorem det_one_add_eq_prod_eigenvalue_real (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    (1+A).det = ∏ i, (1+hA.eigenvalues i) := by
  let U := Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
  have h : 1+A = U (Matrix.diagonal (fun i => 1+hA.eigenvalues i)) := by
    have hd : Matrix.diagonal (fun i => 1+hA.eigenvalues i) =
        Matrix.diagonal (fun _ => (1:ℝ))+Matrix.diagonal hA.eigenvalues :=
      (Matrix.diagonal_add (fun _ => (1:ℝ)) hA.eigenvalues).symm
    rw [hd,map_add,Matrix.diagonal_one,map_one]
    exact congrArg (fun x => 1+x) (real_eigenvectors_diag A hA)
  rw [h,show (U (Matrix.diagonal (fun i => 1+hA.eigenvalues i))).det =
      (Matrix.diagonal (fun i => 1+hA.eigenvalues i)).det from det_conj_unitary_real _ _,
    Matrix.det_diagonal]

theorem sum_eigenvalue_sq_eq_frobenius_real (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    ∑ i, (hA.eigenvalues i)^2 = frobeniusSq A := by
  have hTrace : (A*A).trace = ∑ i, (hA.eigenvalues i)^2 := by
    conv_lhs =>
      rw [real_eigenvectors_diag A hA]
    rw [← map_mul (Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary),trace_conj_unitary_real,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
    simp only [pow_two]
  rw [← hTrace]
  unfold Matrix.trace Matrix.diag frobeniusSq
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  have hswap : A j i = A i j := by
    simpa using hA.apply i j
  rw [hswap,pow_two]

/-- Symmetric remainder with a dimension-free Frobenius cost. The spectral
lower bound is only on the negative side; the log is of a positive determinant. -/
theorem symmetric_logDet_remainder_le (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (hMin : ∀ i, -(1/2:ℝ) ≤ hA.eigenvalues i) :
    0 < (1+A).det ∧
      0 ≤ A.trace-Real.log (1+A).det ∧
      A.trace-Real.log (1+A).det ≤ 2*frobeniusSq A := by
  have hP (i : ι) : 0 < 1+hA.eigenvalues i := by linarith [hMin i]
  rw [det_one_add_eq_prod_eigenvalue_real A hA]
  refine ⟨Finset.prod_pos (fun i _ => hP i),?_⟩
  rw [Real.log_prod (fun i _ => (hP i).ne'),hA.trace_eq_sum_eigenvalues,
    ← Finset.sum_sub_distrib,← sum_eigenvalue_sq_eq_frobenius_real A hA,Finset.mul_sum]
  exact ⟨Finset.sum_nonneg (fun i _ => (log_one_add_remainder_le _ (hMin i)).1),
    Finset.sum_le_sum (fun i _ => (log_one_add_remainder_le _ (hMin i)).2)⟩


open scoped Matrix.Norms.Frobenius

private theorem real_matrix_norm_eq_frobenius (A : Matrix ι ι ℝ) :
    ‖A‖ = Real.sqrt (frobeniusSq A) := by
  rw [Matrix.frobenius_norm_def,Real.sqrt_eq_rpow]
  simp only [frobeniusSq,Real.rpow_two,Real.norm_eq_abs,sq_abs]

omit [DecidableEq ι] in
private theorem trace_transpose_mul_eq_frobenius (A : Matrix ι ι ℝ) :
    (Aᵀ*A).trace = frobeniusSq A := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply,frobeniusSq,pow_two]
  rw [Finset.sum_comm]

private theorem eigenvalue_norm_le_matrix_frob (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (i : ι) : |hA.eigenvalues i| ≤ ‖A‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs,real_matrix_norm_eq_frobenius,Real.sq_sqrt (by unfold frobeniusSq; positivity),
    ← sum_eigenvalue_sq_eq_frobenius_real A hA]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (hA.eigenvalues j)) (Finset.mem_univ i)

/-- For a real matrix not necessarily symmetric, use the Gram matrix to
bound the logarithm of the absolute Jacobian determinant. This is the
quantity in the Gaussian area formula. The constant does not depend on
dimension and the linear term is exactly the trace. -/
theorem abs_logAbsDet_one_add_sub_trace_le (A : Matrix ι ι ℝ)
    (hSmall : Real.sqrt (frobeniusSq A) ≤ 1/5) :
    0 < |(1+A).det| ∧
      |Real.log |(1+A).det| - A.trace| ≤ 6*frobeniusSq A := by
  let H := Aᵀ+A+Aᵀ*A
  have hH : H.IsHermitian := by
    have h₁ := Matrix.isHermitian_transpose_add_self A
    have h₂ := Matrix.isHermitian_conjTranspose_mul_self A
    simpa only [H,Matrix.conjTranspose_eq_transpose_of_trivial] using h₁.add h₂
  have hGram : 1+H = (1+A)ᵀ*(1+A) := by
    unfold H
    rw [Matrix.transpose_add,Matrix.transpose_one,add_mul,mul_add,mul_add,one_mul,one_mul,mul_one]
    abel
  let f := ‖A‖
  have hf : 0 ≤ f := norm_nonneg _
  have hfs : f ≤ 1/5 := by unfold f; rwa [real_matrix_norm_eq_frobenius]
  have hHn : ‖H‖ ≤ (11/5:ℝ)*f := by
    calc
      _ ≤ ‖Aᵀ + A‖+‖Aᵀ*A‖ := norm_add_le _ _
      _ ≤ (‖Aᵀ‖+‖A‖)+‖Aᵀ‖*‖A‖ := add_le_add (norm_add_le _ _) (Matrix.frobenius_norm_mul _ _)
      _ = 2*f+f^2 := by rw [Matrix.frobenius_norm_transpose]; unfold f; ring
      _ ≤ _ := by nlinarith only [mul_nonneg hf (show 0 ≤ 1/5-f by linarith)]
  have hMin (i : ι) : -(1/2:ℝ) ≤ hH.eigenvalues i := by
    have hA : |hH.eigenvalues i| ≤ (1/2:ℝ) :=
      (eigenvalue_norm_le_matrix_frob H hH i).trans (hHn.trans (by linarith))
    exact (abs_le.mp hA).1
  obtain ⟨hP,hL,hU⟩ := symmetric_logDet_remainder_le H hH hMin
  have hDet : (1+H).det = |(1+A).det|^2 := by
    rw [hGram,Matrix.det_mul,Matrix.det_transpose,sq_abs,pow_two]
  have hPos : 0 < |(1+A).det| := by
    rw [hDet] at hP
    exact lt_of_le_of_ne (abs_nonneg _) (fun he => by rw [← he] at hP; norm_num at hP)
  have hLog : Real.log (1+H).det = 2*Real.log |(1+A).det| := by
    rw [hDet,Real.log_pow]
    norm_num
  have hTrace : H.trace = 2*A.trace+frobeniusSq A := by
    unfold H
    rw [Matrix.trace_add,Matrix.trace_add,Matrix.trace_transpose,trace_transpose_mul_eq_frobenius,two_mul]
  have hFrob : frobeniusSq H ≤ (11/5:ℝ)^2*frobeniusSq A := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hHn 2
    rw [mul_pow] at h
    change ‖H‖^2 ≤ (11/5:ℝ)^2*‖A‖^2 at h
    have h0 : 0 ≤ frobeniusSq H := by unfold frobeniusSq; positivity
    have h1 : 0 ≤ frobeniusSq A := by unfold frobeniusSq; positivity
    rw [real_matrix_norm_eq_frobenius H,real_matrix_norm_eq_frobenius A,
      Real.sq_sqrt h0,Real.sq_sqrt h1] at h
    exact h
  have hF₀ : 0 ≤ frobeniusSq A := by unfold frobeniusSq; positivity
  rw [hTrace,hLog] at hL hU
  refine ⟨hPos,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith only [hL,hU,hFrob,hF₀]

end SqrtDiffusion.Predictor.NovemberCausal
