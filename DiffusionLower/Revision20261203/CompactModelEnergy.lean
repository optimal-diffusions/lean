import DiffusionLower.Revision20261203.CompactModelCoordinate
import DiffusionLower.Revision20261203.CompactJointSmooth
import DiffusionLower.Smoothness.SmoothClass
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Convert the checked scalar integral to the actual old-model
normalized mean-square score error, without changing the noise clock. -/

open MeasureTheory Set Real
open scoped ContDiff ENNReal

namespace DiffusionLower.Revision20261203

noncomputable section

theorem compactModelPrior_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] (δ : ℝ) :
    IsProbabilityMeasure (compactModelPrior μ δ) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

theorem compact_model_project_density (μ : Measure ℝ) [IsProbabilityMeasure μ] {δ t : ℝ}
    (ht : 0 < t) (hMeas : Measurable (compactHeatDensity μ δ t)) :
    (smoothed (compactModelPrior μ δ) t).map compactScalarCoord =
      volume.withDensity (fun x => ENNReal.ofReal (compactHeatDensity μ δ t x)) := by
  let _ := compactModelPrior_probability μ δ
  let f := fun x => ENNReal.ofReal (compactHeatDensity μ δ t x)
  let g := compactScalarCoord
  have hg := g.measurePreserving
  ext S hS
  rw [Measure.map_apply hg.measurable hS, Dense.PhysicalChannel.smoothed_eq_withDensity _ ht,
    withDensity_apply _ (hg.measurable hS), withDensity_apply _ hS]
  simp_rw [compact_model_density ht]
  exact hg.setLIntegral_comp_preimage hS hMeas.ennreal_ofReal

def compactModelField (μ : Measure ℝ) (δ : ℝ) : Field 1 := fun t x =>
  if 0 < t then compactScalarCoord.symm
    (deriv (fun y => log (compactHeatDensity μ δ t y)) (compactScalarCoord x))
  else 0

theorem compact_model_field_smooth (μ : Measure ℝ) [IsFiniteMeasure μ] {R : ℝ}
    (hCar : ∀ᵐ y ∂μ, y ∈ Icc (0:ℝ) R) (δ : ℝ)
    (hPos : ∀ t > 0, ∀ x, 0 < compactHeatDensity μ δ t x) :
    IsSmoothField 1 (compactModelField μ δ) := by
  let f := fun q : ℝ × ℝ => deriv (fun y => log (compactHeatDensity μ δ q.1 y)) q.2
  let g := fun q : ℝ × Euc 1 => (q.1, compactScalarCoord q.2)
  have hf : ContDiffOn ℝ ∞ f scalarPositiveTime := compact_heat_score_joint_smooth μ hCar δ hPos
  have hg : ContDiff ℝ ∞ g := contDiff_fst.prodMk
    (compactScalarCoord.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp contDiff_snd)
  have hC : ContDiffOn ℝ ∞ (fun q => compactScalarCoord.symm (f (g q))) (positiveTime 1) :=
    (compactScalarCoord.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
      (hf.comp hg.contDiffOn (fun q hq => hq)))
  apply hC.congr
  intro q hq
  have ht : 0 < q.1 := hq
  simp [compactModelField, ht, f, g]

theorem compact_model_field_measurable {μ : Measure ℝ} {δ : ℝ}
    (hS : IsSmoothField 1 (compactModelField μ δ)) :
    Measurable (compactModelField μ δ).onQueries := by
  classical
  have ho := (isOpen_positiveTime 1).measurableSet
  have H : (compactModelField μ δ).onQueries = (positiveTime 1).piecewise
      (compactModelField μ δ).onQueries (fun _ => 0) := by
    funext q
    by_cases ht : 0 < q.1 <;> simp [Field.onQueries, compactModelField, positiveTime, ht, Set.piecewise]
  rw [H]
  exact hS.continuousOn.measurable_piecewise continuousOn_const ho

theorem compact_model_energy_identity (μ ν : Measure ℝ) [IsProbabilityMeasure ν] {δ t : ℝ}
    (ht : 0 < t) (hD : Differentiable ℝ (compactHeatDensity ν δ t))
    (hP : ∀ x, 0 < compactHeatDensity ν δ t x)
    (hsMeas : Measurable (fun x =>
      (deriv (fun y => log (compactHeatDensity ν δ t y)) x -
        deriv (fun y => log (compactHeatDensity μ δ t y)) x)^2)) :
    let F := fun x => t * compactHeatDensity ν δ t x *
      (deriv (fun y => log (compactHeatDensity ν δ t y)) x -
        deriv (fun y => log (compactHeatDensity μ δ t y)) x)^2
    Integrable F →
      ENNReal.ofReal t * (∫⁻ z, ENNReal.ofReal
        (‖compactModelField μ δ t z - exactScore (compactModelPrior ν δ) t z‖^2)
        ∂(smoothed (compactModelPrior ν δ) t)) = ENNReal.ofReal (∫ x, F x) := by
  intro F hF
  let D := fun x => (deriv (fun y => log (compactHeatDensity ν δ t y)) x -
    deriv (fun y => log (compactHeatDensity μ δ t y)) x)^2
  have he (z : Euc 1) : ‖compactModelField μ δ t z -
      exactScore (compactModelPrior ν δ) t z‖^2 = D (compactScalarCoord z) := by
    rw [compact_model_score ht hD hP, compactModelField, ite_eq_left ht, ← map_sub,
      LinearIsometryEquiv.norm_map, Real.norm_eq_abs, sq_abs]
    unfold D
    ring
  simp_rw [he]
  rw [← lintegral_map hsMeas.ennreal_ofReal compactScalarCoord.continuous.measurable,
    compact_model_project_density ν ht hD.continuous.measurable,
    lintegral_withDensity_eq_lintegral_mul _ hD.continuous.measurable.ennreal_ofReal
      hsMeas.ennreal_ofReal,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [ofReal_integral_eq_lintegral_ofReal hF (Filter.Eventually.of_forall
    fun x => mul_nonneg (mul_nonneg ht.le (hP x).le) (sq_nonneg _))]
  apply lintegral_congr
  intro x
  change ENNReal.ofReal t * (ENNReal.ofReal (compactHeatDensity ν δ t x) *
    ENNReal.ofReal (D x)) = ENNReal.ofReal (t*compactHeatDensity ν δ t x*D x)
  rw [ENNReal.ofReal_mul (mul_nonneg ht.le (hP x).le), ENNReal.ofReal_mul ht.le, mul_assoc]

end
end DiffusionLower.Revision20261203
