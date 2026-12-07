import DiffusionLower.Model.Class
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Point priors

Source: `main_lower.tex`, the proof of Lemma `lem:first-query`, Section 2.3,
which uses the point priors `δ_{±√δ e₁}` with their exact scores.

Two computations about a point mass `δ_{x₀}`:

* its exact score is `s⋆_t(x) = (x₀ - x)/t`, so the field it supplies is jointly
  measurable, which `IsAdmissibleField` requires even at advertised tolerance
  `ε_sc = 0`;
* its covering-based intrinsic dimension `dim_δ` is at most one, so it lies in
  `P_{d,d⋆,δ}` for every `d⋆ ≥ 1`.
-/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace DiffusionLower

variable {d : ℕ}

/-! ### The exact score of a point mass -/

theorem smoothedDensity_dirac (x₀ : Euc d) (t : ℝ) (x : Euc d) :
    smoothedDensity (Measure.dirac x₀) t x = gaussianKernel d t (x - x₀) := by
  rw [smoothedDensity, integral_dirac]

theorem gaussianKernel_pos {t : ℝ} (ht : 0 < t) (z : Euc d) :
    0 < gaussianKernel d t z := by
  rw [gaussianKernel]
  have hb : (0 : ℝ) < 2 * Real.pi * t := by positivity
  exact mul_pos (Real.rpow_pos_of_pos hb _) (Real.exp_pos _)

/-- The Fréchet derivative of the Gaussian density of a point mass. -/
theorem hasFDerivAt_smoothedDensity_dirac {t : ℝ} (ht : 0 < t) (x₀ x : Euc d) :
    HasFDerivAt (smoothedDensity (Measure.dirac x₀) t)
      ((toDual ℝ (Euc d))
        (gaussianKernel d t (x - x₀) • (t⁻¹ • (x₀ - x)))) x := by
  have ht' : t ≠ 0 := ne_of_gt ht
  set K : ℝ := (2 * Real.pi * t) ^ (-(d : ℝ) / 2) with hK
  -- the squared distance
  have hsq : HasFDerivAt (fun y : Euc d => ‖y - x₀‖ ^ 2)
      (2 • innerSL ℝ (x - x₀)) x := by
    simpa using ((hasFDerivAt_id x).sub_const x₀).norm_sq
  -- the exponent
  have hmul : HasFDerivAt (fun y : Euc d => (-(2 * t)⁻¹) * ‖y - x₀‖ ^ 2)
      ((-(2 * t)⁻¹) • (2 • innerSL ℝ (x - x₀))) x := hsq.const_mul _
  have hfun : (fun y : Euc d => (-(2 * t)⁻¹) * ‖y - x₀‖ ^ 2)
      = fun y : Euc d => -‖y - x₀‖ ^ 2 / (2 * t) := by
    funext y; field_simp
  rw [hfun] at hmul
  -- the density
  have hexp := hmul.exp
  have hden := hexp.const_mul K
  have hcongr : (fun y : Euc d => K * Real.exp (-‖y - x₀‖ ^ 2 / (2 * t)))
      = smoothedDensity (Measure.dirac x₀) t := by
    funext y
    rw [smoothedDensity_dirac, gaussianKernel, hK]
  rw [hcongr] at hden
  refine hden.congr_fderiv ?_
  ext y
  have hinner : ⟪x₀ - x, y⟫ = -⟪x - x₀, y⟫ := by
    rw [show x₀ - x = -(x - x₀) by abel, inner_neg_left]
  have hsl : ∀ v w : Euc d, (innerSL ℝ v) w = ⟪v, w⟫ := fun _ _ => rfl
  simp only [toDual_apply_apply, real_inner_smul_left, hinner, hsl,
    smul_apply, smul_eq_mul, nsmul_eq_mul,
    gaussianKernel, hK]
  field_simp
  ring

/-- **The exact score of a point mass is `(x₀ - x)/t`.** -/
theorem exactScore_dirac {t : ℝ} (ht : 0 < t) (x₀ : Euc d) :
    exactScore (Measure.dirac x₀) t = fun x => t⁻¹ • (x₀ - x) := by
  funext x
  have hgrad : gradient (smoothedDensity (Measure.dirac x₀) t) x
      = gaussianKernel d t (x - x₀) • (t⁻¹ • (x₀ - x)) :=
    HasGradientAt.gradient (hasFDerivAt_smoothedDensity_dirac ht x₀ x)
  rw [exactScore, hgrad, smoothedDensity_dirac, smul_smul,
    inv_mul_cancel₀ (ne_of_gt (gaussianKernel_pos ht _)), one_smul]

theorem measurable_exactScore_dirac {t : ℝ} (ht : 0 < t) (x₀ : Euc d) :
    Measurable (exactScore (Measure.dirac x₀) t) := by
  rw [exactScore_dirac ht]
  fun_prop

/-! ### A point mass lies in the admissible class -/

theorem support_dirac (x₀ : Euc d) : (Measure.dirac x₀).support = {x₀} := by
  have hae : ({x₀} : Set (Euc d)) ∈ ae (Measure.dirac x₀) := by
    rw [mem_ae_iff]; simp
  have hsub : (Measure.dirac x₀).support ⊆ {x₀} :=
    Measure.support_subset_of_isClosed isClosed_singleton hae
  refine Set.Subset.antisymm hsub ?_
  have hne : (Measure.dirac x₀ : Measure (Euc d)) ≠ 0 := IsProbabilityMeasure.ne_zero _
  obtain ⟨y, hy⟩ := Measure.nonempty_support hne
  have hyx : y = x₀ := hsub hy
  rw [hyx] at hy
  exact Set.singleton_subset_iff.2 hy

theorem externalCoveringNumber_dirac_support (r : ℝ≥0) (x₀ : Euc d) :
    Metric.externalCoveringNumber r (Measure.dirac x₀).support = (1 : ℕ) := by
  rw [support_dirac]
  refine le_antisymm ?_ ?_
  · have h := Metric.externalCoveringNumber_le_encard_self (ε := r) ({x₀} : Set (Euc d))
    rw [Set.encard_singleton] at h
    rwa [Nat.cast_one]
  · have : ({x₀} : Set (Euc d)).Nonempty := ⟨x₀, rfl⟩
    exact Order.one_le_iff_pos.2 (Metric.externalCoveringNumber_pos_iff.2 this)

/-- `dim_δ(δ_{x₀}) ≤ 1`: one covering ball proves the intrinsic promise. -/
theorem intrinsicDimension_dirac_le_one {δ : ℝ} (hδ : 0 < δ) (x₀ : Euc d) :
    SqrtDiffusion.Channel.intrinsicDimension d δ (Measure.dirac x₀).support ≤ 1 := by
  have hr : (0 : ℝ≥0) < Real.toNNReal (Real.sqrt δ) := by
    simp [Real.toNNReal_pos, Real.sqrt_pos.2 hδ]
  have hcoe : ((Real.toNNReal (Real.sqrt δ) : ℝ≥0) : ℝ) = Real.sqrt δ :=
    Real.coe_toNNReal _ (Real.sqrt_nonneg δ)
  have hbound := SqrtDiffusion.Channel.intrinsicDimension_le_cover_cost (d := d) δ hδ
    (Real.toNNReal (Real.sqrt δ)) hr (Measure.dirac x₀).support
    (externalCoveringNumber_dirac_support _ x₀) (le_refl 1)
  rw [hcoe, Real.sq_sqrt (le_of_lt hδ), div_self (ne_of_gt hδ)] at hbound
  exact le_trans hbound (by simp)

/-- A point mass with second moment at most `d` is an admissible prior. -/
theorem isAdmissiblePrior_dirac {dstar δ : ℝ} (hδ : 0 < δ) (hdstar : 1 ≤ dstar)
    (x₀ : Euc d) (hmom : ‖x₀‖ ^ 2 ≤ (d : ℝ)) :
    IsAdmissiblePrior d dstar δ (Measure.dirac x₀) where
  isProbability := inferInstance
  second_moment := by
    rw [lintegral_dirac]
    calc ENNReal.ofReal (‖x₀‖ ^ 2) ≤ ENNReal.ofReal (d : ℝ) := ENNReal.ofReal_le_ofReal hmom
      _ = (d : ℝ≥0∞) := by simp
  intrinsic := le_trans (intrinsicDimension_dirac_le_one hδ x₀) hdstar

end DiffusionLower
