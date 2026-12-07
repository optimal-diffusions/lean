import SqrtDiffusion.Diffusion.BrownianFiniteDimensionalLaw
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-! # Gaussianity and genuine moments of the constructed unit-path law -/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open MeasureTheory ProbabilityTheory WithLp Set

variable {ι : Type*} [Fintype ι]

theorem unit_values_hasGaussianLaw (t : ι → Icc (0:ℝ) 1) :
    HasGaussianLaw (fun w : UnitPath => fun i => w (t i)) unitPathLaw := by
  classical
  have hG : HasGaussianLaw (fun w : UnitPath => toLp 2 (fun i => w (t i))) unitPathLaw := by
    constructor
    · exact ((MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.comp
        (Measurable.of_eval (fun i => ContinuousMap.measurable_eval (t i)))).aemeasurable
    · rw [unitPathLaw_finite_values]
      infer_instance
  exact hG.map_equiv (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ))

theorem unit_values_mean (t : ι → Icc (0:ℝ) 1) (i : ι) :
    (∫ w : UnitPath, w (t i) ∂unitPathLaw) = 0 := by
  classical
  have hG := (unit_values_hasGaussianLaw t).toLp_pi 2
  have hm : (∫ w : UnitPath, toLp 2 (fun j => w (t j)) ∂unitPathLaw) = 0 := by
    have h := integral_id_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι))
      (S := minMatrix (fun j => (t j).val))
    rw [← unitPathLaw_finite_values t,
      integral_map hG.aemeasurable (show AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ ι => x) _ from by fun_prop)] at h
    exact h
  have h := congrArg (fun x : EuclideanSpace ℝ ι => x i) hm
  rw [eval_integral_piLp (fun j => ((unit_values_hasGaussianLaw t).eval j).integrable)] at h
  exact h

theorem unit_values_covariance (t : ι → Icc (0:ℝ) 1) (i j : ι) :
    cov[fun w : UnitPath => w (t i),fun w : UnitPath => w (t j);unitPathLaw] =
      min (t i).val (t j).val := by
  classical
  rw [← covarianceBilin_apply_basisFun (fun k => ((unit_values_hasGaussianLaw t).eval k).memLp_two),
    unitPathLaw_finite_values,
    covarianceBilin_multivariateGaussian (minMatrix_posSemidef _ (fun k => (t k).property.1))]
  simp [minMatrix]

theorem unit_eval_hasGaussianLaw (t : Icc (0:ℝ) 1) :
    HasGaussianLaw (fun w : UnitPath => w t) unitPathLaw :=
  (unit_values_hasGaussianLaw (fun _ : Unit => t)).eval ()

theorem unit_eval_mean (t : Icc (0:ℝ) 1) : (∫ w : UnitPath, w t ∂unitPathLaw) = 0 :=
  unit_values_mean (fun _ : Unit => t) ()

theorem unit_eval_covariance (s t : Icc (0:ℝ) 1) :
    cov[fun w : UnitPath => w s,fun w : UnitPath => w t;unitPathLaw] = min s.val t.val := by
  simpa using unit_values_covariance (fun b : Bool => if b then t else s) false true

theorem unit_isGaussianProcess : IsGaussianProcess (fun t (w : UnitPath) => w t) unitPathLaw where
  hasGaussianLaw I := unit_values_hasGaussianLaw (fun i : I => i.val)

theorem unit_eval_law (t : Icc (0:ℝ) 1) :
    unitPathLaw.map (fun w => w t) = gaussianReal 0 ⟨t.val,t.property.1⟩ := by
  rw [(unit_eval_hasGaussianLaw t).map_eq_gaussianReal,unit_eval_mean,
    ← covariance_self (ContinuousMap.measurable_eval t).aemeasurable,unit_eval_covariance,min_self]
  congr 1
  exact Real.toNNReal_of_nonneg t.property.1

end SqrtDiffusion.Diffusion.Brownian
