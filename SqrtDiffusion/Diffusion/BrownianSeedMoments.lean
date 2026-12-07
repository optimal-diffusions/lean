import SqrtDiffusion.Diffusion.BrownianSeed
import Mathlib.Probability.Moments.Covariance

/-! # Actual first and second moments of the independent original coordinates -/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem seed_mean (n : ℕ) : (∫ ω : Seed, ω n ∂seedMeasure) = 0 := by
  have h := integral_map (μ := seedMeasure) (φ := fun ω : Seed => ω n)
    (measurable_pi_apply n).aemeasurable
    (show AEStronglyMeasurable (id : ℝ → ℝ) (seedMeasure.map (fun ω => ω n)) from
      measurable_id.aestronglyMeasurable)
  simpa only [id_eq,seed_eval_map,integral_id_gaussianReal] using h.symm

theorem seed_variance (n : ℕ) : Var[fun ω : Seed => ω n; seedMeasure] = 1 := by
  simpa only [id_eq,variance_id_gaussianReal,NNReal.coe_one] using
    (seed_eval_measurePreserving n).variance_fun_comp (f := id) measurable_id.aemeasurable

theorem seed_covariance (n k : ℕ) :
    cov[fun ω : Seed => ω n, fun ω : Seed => ω k; seedMeasure] = if n=k then 1 else 0 := by
  by_cases h : n=k
  · subst k
    rw [ite_eq_left rfl,covariance_self (measurable_pi_apply n).aemeasurable,seed_variance]
  · rw [ite_eq_right h]
    exact (seed_independent.indepFun h).covariance_eq_zero
      (seed_eval_memLp n 2) (seed_eval_memLp k 2)

end SqrtDiffusion.Diffusion.Brownian
