import SqrtDiffusion.Posterior.RetainedTrajectory.LinearForms
import SqrtDiffusion.Channel.TimeContinuity

/-!
# The signed trace combination commutes with scalar-coefficient linear forms (Track A3)

For a perturbation `Δ(z)` of the Euler point the density distortion `eq:query-density` contains the
signed combination `r_s · Δ − tr D_zΔ`.  If `Δ` is a scalar-coefficient linear form
`Σ_p c_p f_p(z)` of nodal data `f_p(z)` (the retained correction `𝒰`, the scaled coefficient
`𝒱`, the auxiliary displacement `±θ ω_{u₊} 𝒱`), then `D_zΔ = Σ_p c_p D_z f_p` and the combination is the
same linear form of the signed combinations of the nodal data (before any absolute value is taken):

`⟪r, Σ c_p f_p⟫ − tr (Σ c_p D_p) = Σ c_p (⟪r, f_p⟫ − tr D_p)`.

This generalizes `signedTrace_linOp` (`Algorithm/Execution/CanonicalSignedTrace.lean`, coefficients
`coeff p u` of the direct operators) to an arbitrary index type and arbitrary real coefficients; it
involves no posterior and no covariance.
-/

noncomputable section

open scoped RealInnerProductSpace BigOperators

namespace SqrtDiffusion.RetainedComparison

variable {ι : Type*} [Fintype ι] {P : Type*} [Fintype P]

/-- **A3.** The signed trace combination `r·Δ − tr DΔ` commutes with scalar-coefficient linear forms
of the nodal data. -/
theorem signedTrace_commutes_linear_form (c : P → ℝ) (f : P → EuclideanSpace ℝ ι)
    (D : P → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (r : EuclideanSpace ℝ ι) :
    ⟪r, retainedCmpLinForm c f⟫ - Channel.operatorTrace (retainedCmpLinForm c D) =
      retainedCmpLinForm c (fun p => ⟪r, f p⟫ - Channel.operatorTrace (D p)) := by
  simp only [retainedCmpLinForm, inner_sum, inner_smul_right, map_sum, map_smul, smul_eq_mul,
    ← Finset.sum_sub_distrib, mul_sub]

/-- The same statement with a real factor `a` multiplying the form (the auxiliary displacement
`±θ ω_{u₊}` times `𝒱`). -/
theorem signedTrace_commutes_linear_form_smul (a : ℝ) (c : P → ℝ)
    (f : P → EuclideanSpace ℝ ι) (D : P → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (r : EuclideanSpace ℝ ι) :
    ⟪r, a • retainedCmpLinForm c f⟫ - Channel.operatorTrace (a • retainedCmpLinForm c D) =
      a * retainedCmpLinForm c (fun p => ⟪r, f p⟫ - Channel.operatorTrace (D p)) := by
  rw [inner_smul_right, map_smul, smul_eq_mul, ← mul_sub, signedTrace_commutes_linear_form]

/-- The scalar-valued form acting on the signed data is a plain weighted sum. -/
theorem retainedCmpLinForm_real {P' : Type*} [Fintype P'] (c : P' → ℝ) (t : P' → ℝ) :
    retainedCmpLinForm c t = ∑ p, c p * t p := by
  simp [retainedCmpLinForm]

end SqrtDiffusion.RetainedComparison
