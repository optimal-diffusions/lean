import SqrtDiffusion.Posterior.EulerDensity
import SqrtDiffusion.Posterior.PositiveSecondMoment
import SqrtDiffusion.Predictor.PicardContractionLog
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace SqrtDiffusion.Predictor
open Posterior
variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "E" => EuclideanSpace ℝ d

/-- Standard matrix entries flattened into a genuine Euclidean space. -/
def clmFlat : (E →L[ℝ] E) →ₗ[ℝ] EuclideanSpace ℝ (d × d) where
  toFun A := WithLp.toLp 2 (fun p => clmMatrix A p.1 p.2)
  map_add' A B := by ext p; simp [clmMatrix_add]
  map_smul' c A := by ext p; simp [clmMatrix_smul]

theorem norm_clmFlat (A : E →L[ℝ] E) :
    ‖clmFlat A‖ = Real.sqrt (clmFrobeniusSq A) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp [clmFlat, clmFrobeniusSq, frobeniusSq, Fintype.sum_prod_type, Real.norm_eq_abs]

theorem sqrt_clmFrobeniusSq_sub_le (A B : E →L[ℝ] E) :
    Real.sqrt (clmFrobeniusSq (A - B)) ≤
      Real.sqrt (clmFrobeniusSq A) + Real.sqrt (clmFrobeniusSq B) := by
  simp only [← norm_clmFlat, map_sub]
  exact norm_sub_le _ _

theorem sqrt_clmFrobeniusSq_smul (c : ℝ) (A : E →L[ℝ] E) :
    Real.sqrt (clmFrobeniusSq (c • A)) = |c| * Real.sqrt (clmFrobeniusSq A) := by
  simp only [← norm_clmFlat, map_smul, norm_smul, Real.norm_eq_abs]

theorem clmFrobeniusSq_adjoint (A : E →L[ℝ] E) :
    clmFrobeniusSq A.adjoint = clmFrobeniusSq A := by
  have he (i j : d) : clmMatrix A.adjoint i j = clmMatrix A j i := by
    have hh := A.adjoint_inner_left (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    simpa [clmMatrix_apply, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_right] using hh
  simp only [clmFrobeniusSq, frobeniusSq, he]
  exact Finset.sum_comm

theorem sqrt_clmFrobeniusSq_comp_le_left (A B : E →L[ℝ] E) :
    Real.sqrt (clmFrobeniusSq (A.comp B)) ≤
      ‖A‖ * Real.sqrt (clmFrobeniusSq B) := by
  have hs : clmFrobeniusSq (A.comp B) ≤ ‖A‖ ^ 2 * clmFrobeniusSq B := by
    simp only [clmFrobeniusSq_eq_sum, Finset.mul_sum, ContinuousLinearMap.comp_apply]
    apply Finset.sum_le_sum
    intro j _
    calc
      ‖A (B (EuclideanSpace.single j 1))‖ ^ 2 ≤
          (‖A‖ * ‖B (EuclideanSpace.single j 1)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2
      _ = ‖A‖ ^ 2 * ‖B (EuclideanSpace.single j 1)‖ ^ 2 := mul_pow _ _ _
  calc
    Real.sqrt (clmFrobeniusSq (A.comp B)) ≤
        Real.sqrt (‖A‖ ^ 2 * clmFrobeniusSq B) := Real.sqrt_le_sqrt hs
    _ = ‖A‖ * Real.sqrt (clmFrobeniusSq B) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Dimension-free mixed Frobenius/operator composition bound. -/
theorem sqrt_clmFrobeniusSq_comp_le (A B : E →L[ℝ] E) :
    Real.sqrt (clmFrobeniusSq (A.comp B)) ≤
      Real.sqrt (clmFrobeniusSq A) * ‖B‖ := by
  have hh := sqrt_clmFrobeniusSq_comp_le_left B.adjoint A.adjoint
  rw [← ContinuousLinearMap.adjoint_comp, clmFrobeniusSq_adjoint,
    clmFrobeniusSq_adjoint] at hh
  simpa [mul_comm] using hh

/-- Flattening commutes exactly with every scalar-coefficient nodal operator. -/
theorem clmFlat_linOp {α : Type*} [Fintype α] (coeff : α → ℝ → ℝ)
    (A : α → E →L[ℝ] E) (u : ℝ) :
    clmFlat (linOp coeff A u) = linOp coeff (fun p => clmFlat (A p)) u := by
  simp [linOp]

/-- Frobenius-valued fine estimate, separate from the operator-norm estimate. -/
theorem directFine_frobenius_bound_log {N : ℕ} (hN : 0 < N) (s : ℝ)
    {h : ℝ} (hh : 0 < h) (A : Fin (N + 1) → E →L[ℝ] E)
    (B : ℝ) (hB : 0 ≤ B) (hA : ∀ p, Real.sqrt (clmFrobeniusSq (A p)) ≤ B)
    (u : ℝ) (hu : u ∈ Set.Icc s (s + h)) :
    Real.sqrt (clmFrobeniusSq
      (linOp (directFineCoeff (by omega : 2 ≤ N + 1) s h) A u)) ≤
        lebesgueLog N * B * (u - s) := by
  rw [← norm_clmFlat, clmFlat_linOp, ← directFineOp_eq_linOp]
  exact directFine_nodal_bound_log hN s hh (fun p => clmFlat (A p)) B hB
    (fun p => by simpa only [norm_clmFlat] using hA p) u hu

/-- Frobenius-valued coarse estimate for the actual paired scalar coefficients. -/
theorem directCoarse_frobenius_bound_log {N : ℕ} (hN : 0 < N) (s : ℝ)
    {h : ℝ} (hh : 0 < h) (A : Fin (N + 1) × Fin (N + 1) → E →L[ℝ] E)
    (B : ℝ) (hB : 0 ≤ B) (hA : ∀ p, Real.sqrt (clmFrobeniusSq (A p)) ≤ B)
    (u : ℝ) (hu : u ∈ Set.Icc s (s + h)) :
    Real.sqrt (clmFrobeniusSq
      (linOp (directCoarseCoeff (by omega : 2 ≤ N + 1) s h) A u)) ≤
        lebesgueLog N * B * (u - s) := by
  rw [← norm_clmFlat, clmFlat_linOp, ← directCoarseOp_eq_linOp]
  exact directCoarse_nodal_bound_log hN s hh (fun i j => clmFlat (A (i, j))) B hB
    (fun i j => by simpa only [norm_clmFlat] using hA (i, j)) u hu

omit [DecidableEq d] in
/-- Operator-valued fine estimate; its hypotheses use the operator norm. -/
theorem directFine_operator_bound_log {N : ℕ} (hN : 0 < N) (s : ℝ)
    {h : ℝ} (hh : 0 < h) (A : Fin (N + 1) → E →L[ℝ] E)
    (B : ℝ) (hB : 0 ≤ B) (hA : ∀ p, ‖A p‖ ≤ B)
    (u : ℝ) (hu : u ∈ Set.Icc s (s + h)) :
    ‖linOp (directFineCoeff (by omega : 2 ≤ N + 1) s h) A u‖ ≤
        lebesgueLog N * B * (u - s) := by
  rw [← directFineOp_eq_linOp]
  exact directFine_nodal_bound_log hN s hh A B hB hA u hu

omit [DecidableEq d] in
/-- Operator-valued coarse estimate; no Frobenius bound is inferred from it. -/
theorem directCoarse_operator_bound_log {N : ℕ} (hN : 0 < N) (s : ℝ)
    {h : ℝ} (hh : 0 < h) (A : Fin (N + 1) × Fin (N + 1) → E →L[ℝ] E)
    (B : ℝ) (hB : 0 ≤ B) (hA : ∀ p, ‖A p‖ ≤ B)
    (u : ℝ) (hu : u ∈ Set.Icc s (s + h)) :
    ‖linOp (directCoarseCoeff (by omega : 2 ≤ N + 1) s h) A u‖ ≤
        lebesgueLog N * B * (u - s) := by
  rw [← directCoarseOp_eq_linOp]
  exact directCoarse_nodal_bound_log hN s hh (fun i j => A (i, j)) B hB
    (fun i j => hA (i, j)) u hu

end SqrtDiffusion.Predictor
