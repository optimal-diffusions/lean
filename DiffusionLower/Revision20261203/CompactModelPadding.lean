import DiffusionLower.Revision20261203.CompactModelEnergy
import DiffusionLower.Revision20261203.CompactIntrinsicGeometry
import DiffusionLower.Main.RevisedPadding

/-! Reuse the prior version's actual physical score and energy padding
lemmas, keeping the intrinsic support estimate from the new compact tail. -/

open MeasureTheory Set Real
open scoped ENNReal ContDiff

namespace DiffusionLower.Revision20261203

noncomputable section

open _root_.DiffusionLower.Dense (embeddedPrior embeddedField padding projection)
open RevisedPadding (spatial_pad)

theorem compact_model_padding_eq {d : ℕ} (hd : 1 ≤ d) (μ : Measure ℝ) (δ : ℝ) :
    embeddedPrior hd 1 (compactModelPrior μ δ) =
      μ.map (compactLineMap (EuclideanSpace.single (Fin.castLE hd 0) (1:ℝ)) δ) := by
  have hB (y : ℝ) : compactScalarCoord.symm y =
      y • EuclideanSpace.basisFun (Fin 1) ℝ 0 := by
    apply compactScalarCoord.injective
    rw [LinearIsometryEquiv.apply_symm_apply, map_smul]
    simp [EuclideanSpace.basisFun_apply]
  rw [embeddedPrior, compactModelPrior, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext y
  simp only [Function.comp_apply, one_smul]
  rw [hB, map_smul, Dense.padding_basis, EuclideanSpace.basisFun_apply]
  rfl

theorem compact_model_memLp (μ : Measure ℝ) [IsProbabilityMeasure μ] (δ : ℝ)
    {R : ℝ} (hCar : ∀ᵐ y ∂μ, y ∈ Icc (0:ℝ) R) :
    MemLp id 2 (compactModelPrior μ δ) := by
  let _ := compactModelPrior_probability μ δ
  apply MemLp.of_bound (by fun_prop) (sqrt δ*R)
  unfold compactModelPrior
  apply (ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)).2
  filter_upwards [hCar] with y hy
  change ‖compactScalarCoord.symm (sqrt δ*y)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (sqrt_nonneg _) hy.1)]
  exact mul_le_mul_of_nonneg_left hy.2 (sqrt_nonneg _)

theorem compact_padded_model_score {d : ℕ} (hd : 1 ≤ d) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (δ : ℝ) {t : ℝ} (ht : 0 < t) {R : ℝ}
    (hCar : ∀ᵐ y ∂μ, y ∈ Icc (0:ℝ) R)
    (hD : Differentiable ℝ (compactHeatDensity μ δ t))
    (hPos : ∀ x, 0 < compactHeatDensity μ δ t x) (x : Euc d) :
    exactScore (embeddedPrior hd 1 (compactModelPrior μ δ)) t x =
      embeddedField hd 1 (compactModelField μ δ) t x := by
  let _ := compactModelPrior_probability μ δ
  rw [Dense.exactScore_embeddedPrior hd zero_lt_one ht _
    (compact_model_memLp μ δ hCar), embeddedField, ite_eq_left ht]
  have hEq : Dense.localVariance (1:ℝ) t = t := by simp [Dense.localVariance]
  rw [hEq, compact_model_score ht hD hPos, compactModelField, ite_eq_left ht]

theorem compact_model_field_spatial (μ : Measure ℝ) {δ u C : ℝ}
    (hu : 0 < u) (hC : 0 ≤ C)
    (hL : ∀ t ≥ u, LipschitzWith (toNNReal C)
      (fun x => deriv (fun y => log (compactHeatDensity μ δ t y)) x)) :
    SpatialLipschitzOn u C (compactModelField μ δ) := by
  intro t ht x y
  have ht0 := hu.trans_le ht
  have h := (hL t ht).dist_le_mul (compactScalarCoord x) (compactScalarCoord y)
  rw [Real.coe_toNNReal _ hC, compactScalarCoord.dist_map] at h
  simp only [compactModelField, ite_eq_left ht0, ← map_sub, LinearIsometryEquiv.norm_map]
  simpa only [dist_eq_norm] using h

end
end DiffusionLower.Revision20261203
