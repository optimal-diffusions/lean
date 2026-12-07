import SqrtDiffusion.Diffusion.BrownianTimeScaling

/-! # Finite-dimensional law and moments on any fixed finite interval -/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open MeasureTheory ProbabilityTheory WithLp Set

variable {a b : ℝ} (hab : a ≤ b)

theorem scalar_values_hasGaussianLaw {ι : Type*} [Fintype ι] (t : ι → Icc a b) :
    HasGaussianLaw (fun w : ScalarPath a b => fun i => w (t i)) (scalarPathLaw hab) := by
  have hm : Measurable (fun w : ScalarPath a b => fun i => w (t i)) :=
    Measurable.of_eval (fun i => ContinuousMap.measurable_eval (t i))
  have hG : HasGaussianLaw
      (fun w : UnitPath => fun i => timeScaledPath hab w (t i)) unitPathLaw := by
    convert (unit_values_hasGaussianLaw (fun i => normalizeTime hab (t i))).fun_smul
      (Real.sqrt (b-a)) using 1
    funext w i
    rfl
  constructor
  · exact hm.aemeasurable
  · change IsGaussian ((unitPathLaw.map (timeScaledPath hab)).map _)
    rw [Measure.map_map hm (measurable_timeScaledPath hab)]
    exact hG.isGaussian_map

theorem scalar_eval_hasGaussianLaw (t : Icc a b) :
    HasGaussianLaw (fun w : ScalarPath a b => w t) (scalarPathLaw hab) :=
  (scalar_values_hasGaussianLaw hab (fun _ : Unit => t)).eval ()

theorem scalar_isGaussianProcess :
    IsGaussianProcess (fun t (w : ScalarPath a b) => w t) (scalarPathLaw hab) where
  hasGaussianLaw I := scalar_values_hasGaussianLaw hab (fun i : I => i.val)

theorem scalar_eval_mean (t : Icc a b) :
    (∫ w : ScalarPath a b, w t ∂scalarPathLaw hab) = 0 := by
  rw [scalarPathLaw,integral_map (measurable_timeScaledPath hab).aemeasurable
    (ContinuousMap.measurable_eval t).aestronglyMeasurable]
  simp only [timeScaledPath_apply,integral_const_mul,unit_eval_mean,mul_zero]

theorem scalar_eval_covariance (s t : Icc a b) :
    cov[fun w : ScalarPath a b => w s,fun w : ScalarPath a b => w t;scalarPathLaw hab] =
      min (s.val-a) (t.val-a) := by
  rw [scalarPathLaw,covariance_map_fun
    (ContinuousMap.measurable_eval s).aestronglyMeasurable
    (ContinuousMap.measurable_eval t).aestronglyMeasurable
    (measurable_timeScaledPath hab).aemeasurable]
  simp only [timeScaledPath_apply,covariance_const_mul_left,covariance_const_mul_right,
    unit_eval_covariance]
  rw [← mul_assoc,← pow_two]
  exact timeScaled_covariance hab s t

theorem scalarPathLaw_finite_values {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι → Icc a b) :
    (scalarPathLaw hab).map (fun w => toLp 2 (fun i => w (t i))) =
      multivariateGaussian 0 (minMatrix (fun i => (t i).val-a)) := by
  apply gaussian_vector_law (scalar_values_hasGaussianLaw hab t)
    (minMatrix_posSemidef _ (fun i => sub_nonneg.mpr (t i).property.1))
  · intro i
    exact scalar_eval_mean hab (t i)
  · intro i j
    exact scalar_eval_covariance hab (t i) (t j)

end SqrtDiffusion.Diffusion.Brownian
