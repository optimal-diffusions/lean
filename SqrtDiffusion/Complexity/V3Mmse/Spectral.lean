import SqrtDiffusion.Posterior.LogDetBounds
import SqrtDiffusion.Posterior.EulerDensity
import Mathlib.Analysis.InnerProductSpace.Trace

/-! # Spectral calculus for the finite MMSE decrement

Elementary spectral facts about a real positive semidefinite matrix `A` (the
normalized posterior covariance `C_u(x)` of the manuscript, as
`Posterior.channelCovMat`): the matrix `S_h(A) = A² (I + hA)⁻¹` of
`lem:mmse-increment`, the resolvent `A (I + tA)⁻¹`, and the traces of both as sums
over the eigenvalues. All statements are pointwise in `A`.
-/

noncomputable section
open scoped RealInnerProductSpace
open Matrix

namespace SqrtDiffusion.Complexity.V3Mmse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `𝒮_h(A) = A² (I + hA)⁻¹` of `lem:mmse-increment`. -/
def Smat (h : ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ := A * A * (1 + h • A)⁻¹

lemma isUnit_one_add_smul {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    IsUnit (1 + t • A) :=
  (Matrix.PosDef.one.add_posSemidef (hA.smul ht)).isUnit

lemma isUnit_det_one_add_smul {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    IsUnit (1 + t • A).det :=
  (isUnit_iff_isUnit_det _).mp (isUnit_one_add_smul hA ht)

lemma one_add_smul_mul_inv {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t • A) * (1 + t • A)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_one_add_smul hA ht)

lemma inv_mul_one_add_smul {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t • A)⁻¹ * (1 + t • A) = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_one_add_smul hA ht)

/-- The resolvent acts on each eigenvector of `A` by the scalar `(1+tλ)⁻¹`. -/
lemma inv_mulVec_eigenvector {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    (1 + t • A)⁻¹ *ᵥ (hA.isHermitian.eigenvectorBasis i).ofLp =
      (1 + t * hA.isHermitian.eigenvalues i)⁻¹ • (hA.isHermitian.eigenvectorBasis i).ofLp := by
  have hpos : 0 < 1 + t * hA.isHermitian.eigenvalues i :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht (hA.eigenvalues_nonneg i))
  have h1 : (1 + t • A) *ᵥ (hA.isHermitian.eigenvectorBasis i).ofLp =
      (1 + t * hA.isHermitian.eigenvalues i) • (hA.isHermitian.eigenvectorBasis i).ofLp := by
    rw [add_mulVec, one_mulVec, smul_mulVec, hA.isHermitian.mulVec_eigenvectorBasis, smul_smul]
    rw [add_smul, one_smul]
  have h2 := congrArg (fun v => (1 + t • A)⁻¹ *ᵥ v) h1
  simp only [mulVec_mulVec, inv_mul_one_add_smul hA ht, one_mulVec, mulVec_smul] at h2
  exact (eq_inv_smul_iff₀ hpos.ne').mpr h2.symm

/-- A matrix diagonal in the eigenbasis of `A` has trace the sum of its eigenvalues. -/
lemma trace_eq_sum_of_mulVec_eigenvector {A : Matrix ι ι ℝ} (hH : A.IsHermitian)
    (B : Matrix ι ι ℝ) (β : ι → ℝ)
    (h : ∀ i, B *ᵥ (hH.eigenvectorBasis i).ofLp = β i • (hH.eigenvectorBasis i).ofLp) :
    Matrix.trace B = ∑ i, β i := by
  have h1 : Matrix.trace B = Channel.operatorTrace (Posterior.matrixCLM B) := by
    rw [← Posterior.trace_clmMatrix, Posterior.clmMatrix_matrixCLM]
  rw [h1]
  change LinearMap.trace ℝ (EuclideanSpace ℝ ι) (Posterior.matrixCLM B).toLinearMap = _
  rw [LinearMap.trace_eq_sum_inner _ hH.eigenvectorBasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : Posterior.matrixCLM B (hH.eigenvectorBasis i) = β i • hH.eigenvectorBasis i := by
    rw [Posterior.matrixCLM_eq_mulVec]
    exact congrArg (WithLp.toLp 2) (h i)
  change inner ℝ (hH.eigenvectorBasis i) (Posterior.matrixCLM B (hH.eigenvectorBasis i)) = _
  rw [h2, inner_smul_right, real_inner_self_eq_norm_sq, hH.eigenvectorBasis.orthonormal.norm_eq_one]
  simp

lemma trace_eq_sum_eigenvalues' {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    Matrix.trace A = ∑ i, hA.isHermitian.eigenvalues i := by
  simpa using hA.isHermitian.trace_eq_sum_eigenvalues

/-- `tr A (I+tA)⁻¹ = ∑ λ/(1+tλ)`. -/
lemma trace_mul_inv {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    Matrix.trace (A * (1 + t • A)⁻¹) =
      ∑ i, hA.isHermitian.eigenvalues i / (1 + t * hA.isHermitian.eigenvalues i) := by
  apply trace_eq_sum_of_mulVec_eigenvector hA.isHermitian
  intro i
  rw [← mulVec_mulVec, inv_mulVec_eigenvector hA ht, mulVec_smul, hA.isHermitian.mulVec_eigenvectorBasis,
    smul_smul]
  congr 1
  field_simp

/-- `tr 𝒮_h(A) = ∑ λ²/(1+hλ)`. -/
lemma trace_Smat {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    Matrix.trace (Smat t A) =
      ∑ i, hA.isHermitian.eigenvalues i ^ 2 / (1 + t * hA.isHermitian.eigenvalues i) := by
  apply trace_eq_sum_of_mulVec_eigenvector hA.isHermitian
  intro i
  unfold Smat
  rw [← mulVec_mulVec, ← mulVec_mulVec, inv_mulVec_eigenvector hA ht]
  simp only [mulVec_smul, hA.isHermitian.mulVec_eigenvectorBasis, smul_smul]
  congr 1
  field_simp

lemma trace_Smat_nonneg {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Matrix.trace (Smat t A) := by
  rw [trace_Smat hA ht]
  exact Finset.sum_nonneg fun i _ =>
    div_nonneg (sq_nonneg _) (add_nonneg zero_le_one (mul_nonneg ht (hA.eigenvalues_nonneg i)))

/-- `tr A − tr A(I+tA)⁻¹ = t tr 𝒮_t(A)`. -/
lemma trace_sub_trace_mul_inv {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    Matrix.trace A - Matrix.trace (A * (1 + t • A)⁻¹) = t * Matrix.trace (Smat t A) := by
  rw [trace_eq_sum_eigenvalues' hA, trace_mul_inv hA ht, trace_Smat hA ht, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpos : 1 + t * hA.isHermitian.eigenvalues i ≠ 0 :=
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht (hA.eigenvalues_nonneg i))).ne'
  rw [eq_comm, ← sub_eq_zero]
  field_simp
  ring

lemma trace_mul_inv_nonneg {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Matrix.trace (A * (1 + t • A)⁻¹) := by
  rw [trace_mul_inv hA ht]
  exact Finset.sum_nonneg fun i _ =>
    div_nonneg (hA.eigenvalues_nonneg i) (add_nonneg zero_le_one (mul_nonneg ht (hA.eigenvalues_nonneg i)))

lemma trace_mul_inv_le_trace {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    Matrix.trace (A * (1 + t • A)⁻¹) ≤ Matrix.trace A := by
  have := trace_sub_trace_mul_inv hA ht
  have h2 := trace_Smat_nonneg hA ht
  nlinarith

/-- Comparison of the two resolvent scales: `h tr 𝒮_h ≤ t tr 𝒮_t` for `0 ≤ h ≤ t`. -/
lemma mul_trace_Smat_le {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {h t : ℝ} (hh : 0 ≤ h) (hht : h ≤ t) :
    h * Matrix.trace (Smat h A) ≤ t * Matrix.trace (Smat t A) := by
  have ht : 0 ≤ t := hh.trans hht
  rw [trace_Smat hA hh, trace_Smat hA ht, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hl := hA.eigenvalues_nonneg i
  have h1 : 0 < 1 + h * hA.isHermitian.eigenvalues i := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hh hl)
  have h2 : 0 < 1 + t * hA.isHermitian.eigenvalues i := add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht hl)
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ h1 h2]
  have : 0 ≤ (t - h) * hA.isHermitian.eigenvalues i ^ 2 := mul_nonneg (sub_nonneg.mpr hht) (sq_nonneg _)
  nlinarith [mul_nonneg this (sub_nonneg.mpr hht), mul_nonneg hh hl, mul_nonneg ht hl]

/-- Tail lower bound: `tr 𝒮_t(A) ≥ |A|_F² / (1 + t |A|_F)` (the spectral calculus of the
manuscript, `tr[tC²(I+tC)⁻¹] ≥ tF²/(1+tF)`). -/
lemma frobeniusSq_div_le_trace_Smat {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    Posterior.frobeniusSq A / (1 + t * Real.sqrt (Posterior.frobeniusSq A)) ≤
      Matrix.trace (Smat t A) := by
  have hF : Posterior.frobeniusSq A = ∑ i, hA.isHermitian.eigenvalues i ^ 2 :=
    SqrtDiffusion.Tests.frobeniusSq_eq_sum_eigenvalues_sq A hA.isHermitian
  have hF0 : 0 ≤ Real.sqrt (Posterior.frobeniusSq A) := Real.sqrt_nonneg _
  have hden : 0 < 1 + t * Real.sqrt (Posterior.frobeniusSq A) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht hF0)
  have hle' : ∀ i, hA.isHermitian.eigenvalues i ≤ Real.sqrt (Posterior.frobeniusSq A) := by
    intro i
    apply Real.le_sqrt_of_sq_le
    rw [hF]
    exact Finset.single_le_sum (f := fun j => hA.isHermitian.eigenvalues j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  generalize Real.sqrt (Posterior.frobeniusSq A) = F at hF0 hden hle' ⊢
  rw [trace_Smat hA ht, hF, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have hl := hA.eigenvalues_nonneg i
  have hle := hle' i
  have h1 : 0 < 1 + t * hA.isHermitian.eigenvalues i := add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht hl)
  apply div_le_div_of_nonneg_left (sq_nonneg _) h1
  nlinarith [mul_le_mul_of_nonneg_left hle ht]

/-- `log(1+x) ≥ x/(1+x)`. -/
lemma div_le_log_one_add {x : ℝ} (hx : 0 ≤ x) : x / (1 + x) ≤ Real.log (1 + x) := by
  have h1 : 0 < 1 + x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at h
  have h2 : (1 + x)⁻¹ - 1 = -(x / (1 + x)) := by field_simp; ring
  linarith

/-- `tr B − log det(I+B) ≤ tr 𝒮_1(B)` for `B ⪰ 0`. -/
lemma trace_sub_log_det_le {B : Matrix ι ι ℝ} (hB : B.PosSemidef) :
    Matrix.trace B - Real.log (1 + B).det ≤ Matrix.trace (Smat 1 B) := by
  have hH := hB.isHermitian
  rw [Posterior.det_one_add_eq_prod hH,
    Real.log_prod (fun i _ => by have := hB.eigenvalues_nonneg i; positivity),
    trace_eq_sum_eigenvalues' hB, trace_Smat hB zero_le_one, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hl := hB.eigenvalues_nonneg i
  have h1 := div_le_log_one_add hl
  have h2 : hH.eigenvalues i ^ 2 / (1 + 1 * hH.eigenvalues i) =
      hH.eigenvalues i - hH.eigenvalues i / (1 + hH.eigenvalues i) := by
    field_simp
    ring
  rw [h2]
  linarith

end SqrtDiffusion.Complexity.V3Mmse
