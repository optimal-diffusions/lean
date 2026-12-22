import DiffusionLower.Revision20261203.CompactHeatLaws
import DiffusionLower.Dense.Embedding
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Scalar ↔ one-dimensional Euclidean coordinate, with exact score
transport for the unmodified physical oracle model. -/

open MeasureTheory ProbabilityTheory Set InnerProductSpace
open scoped RealInnerProductSpace

namespace DiffusionLower.Revision20261203

noncomputable section

def compactScalarCoord : Euc 1 ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv
  norm_map' x := by
    change ‖x (0 : Fin 1)‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

@[simp] theorem compactScalarCoord_apply (x : Euc 1) : compactScalarCoord x = x 0 := rfl

def compactModelPrior (μ : Measure ℝ) (δ : ℝ) : Measure (Euc 1) :=
  μ.map (fun y => compactScalarCoord.symm (Real.sqrt δ*y))

theorem compact_model_density {μ : Measure ℝ} {δ t : ℝ}
    (ht : 0 < t) (x : Euc 1) :
    smoothedDensity (compactModelPrior μ δ) t x =
      compactHeatDensity μ δ t (compactScalarCoord x) := by
  unfold smoothedDensity compactModelPrior compactHeatDensity
  rw [integral_map (by fun_prop) (by unfold gaussianKernel; fun_prop)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  change gaussianKernel 1 t (x - compactScalarCoord.symm (Real.sqrt δ*y)) =
    gaussianPDFReal (Real.sqrt δ*y) (Real.toNNReal t) (compactScalarCoord x)
  have hn : ‖x - compactScalarCoord.symm (Real.sqrt δ*y)‖^2 =
      (compactScalarCoord x - Real.sqrt δ*y)^2 := by
    rw [← compactScalarCoord.norm_map, map_sub, LinearIsometryEquiv.apply_symm_apply,
      Real.norm_eq_abs, sq_abs]
  rw [gaussianKernel, hn, gaussianPDFReal, Real.coe_toNNReal _ ht.le]
  congr 1
  have hp : 0 ≤ 2*Real.pi*t := by positivity
  rw [Nat.cast_one, neg_div, Real.rpow_neg hp, Real.sqrt_eq_rpow]

theorem compact_model_score {μ : Measure ℝ} {δ t : ℝ} (ht : 0 < t)
    (hDiff : Differentiable ℝ (compactHeatDensity μ δ t))
    (hPos : ∀ x, 0 < compactHeatDensity μ δ t x) (x : Euc 1) :
    exactScore (compactModelPrior μ δ) t x =
      compactScalarCoord.symm
        (deriv (fun y => Real.log (compactHeatDensity μ δ t y)) (compactScalarCoord x)) := by
  let f := compactHeatDensity μ δ t
  let v := compactScalarCoord x
  let A := (compactScalarCoord.toContinuousLinearEquiv : Euc 1 ≃L[ℝ] ℝ).toContinuousLinearMap
  have hA : A x = v := rfl
  have hEq : smoothedDensity (compactModelPrior μ δ) t = f ∘ A :=
    funext (compact_model_density ht)
  have hD : HasDerivAt f (deriv f v) v := (hDiff v).hasDerivAt
  have hF := hD.hasFDerivAt.comp x A.hasFDerivAt
  have hG : HasGradientAt (f ∘ A) (compactScalarCoord.symm (deriv f v)) x := by
    apply hasGradientAt_iff_hasFDerivAt.2
    convert hF using 1
    ext w
    change ⟪compactScalarCoord.symm (deriv f v),w⟫_ℝ = _
    rw [← compactScalarCoord.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    simp [A]
  unfold exactScore
  rw [hEq, hG.gradient, (hD.log (hPos v).ne').deriv, ← map_smul]
  congr 1
  change (f v)⁻¹ * deriv f v = deriv f v / f v
  ring

end
end DiffusionLower.Revision20261203
