import SqrtDiffusion.Posterior.EulerDensity

/-! # Dimension-free trace contraction for actual continuous linear maps

This is the existing matrix Frobenius trace inequality in the exact standard
basis convention used by channel covariance and canonical Picard derivatives.
It remains valid in dimension zero and assumes no symmetry of either map.
-/
noncomputable section
namespace SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The standard-basis matrix preserves the order of continuous-linear-map composition. -/
theorem clmMatrix_comp (A B : E →L[ℝ] E) :
    clmMatrix (A.comp B) = clmMatrix A * clmMatrix B := by
  unfold clmMatrix
  exact LinearMap.toMatrix_comp _ _ _ A.toLinearMap B.toLinearMap

/-- Trace contraction in two Frobenius norms, with no dimension factor. -/
theorem abs_operatorTrace_comp_le_frobenius (A B : E →L[ℝ] E) :
    |Channel.operatorTrace (A.comp B)| ≤
      Real.sqrt (clmFrobeniusSq A) * Real.sqrt (clmFrobeniusSq B) := by
  rw [← trace_clmMatrix, clmMatrix_comp]
  exact abs_trace_mul_le (clmMatrix A) (clmMatrix B)

end SqrtDiffusion.Posterior
