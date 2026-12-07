import SqrtDiffusion.Posterior.TrajectoryNeighborhood.HullMeanNorm
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullAnalytic
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullConvergence
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullMoments
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget

/-! # Dimension-free norm control for the genuine complex hull mean -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace
namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Posterior
variable {θ : ℝ}
variable {ι : Type*} [Fintype ι]

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {κ : Type*} [Fintype κ]

variable (θ) in
/-- Literal L2 budget produced by the normalized interpolation and Euler tilt. -/
def positiveHullL2Budget (s : ℝ) (z : EuclideanSpace ℝ ι) (u : κ → ℝ)
    (x : κ → EuclideanSpace ℝ ι) (σ : κ → ℂ) (c : ℂ) (Dbar : ℝ) : ℝ :=
  32 * interpolationRemainderConstant 2 * (∑ i, (σ i).re) *
    (∑ i, (InformationTheory.klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (u i) (x i))).toReal) + 3584 * (‖c‖ * Dbar / ((2*θ/5)))^2

/-- The actual complex centered mean has squared norm at most twice L times its L2 budget. -/
theorem positiveTrajectory_mean_norm_sq {s : ℝ} {z : EuclideanSpace ℝ ι}
    {u : κ → ℝ} {x : κ → EuclideanSpace ℝ ι} {L D Q δ : ℝ}
    (hT : PositiveTrajectoryTested θ prior s z u x L D Q δ)
    {σ : κ → ℂ} {c : ℂ} {cbar : ℝ} (hσ : HullCoefficients σ c cbar)
    (hc : 64 * ‖c‖ * (positiveTrajectoryBudget L D Q δ +
      Real.log (16 / (((2*θ/5)) * min 1 L))) ≤ (2*θ/5))
    (ha : trajCoeff σ c ∈ (trajectoryCoefficientSlab θ)) :
    ‖normalizedHullIntegral (Channel.posterior prior s z)
      (fun y => realEuclideanComplexification (Channel.posteriorFluctuation prior s z y))
      (trajStat prior s z u x) (trajCoeff σ c)‖^2 ≤
      2 * positiveHullL2Budget θ prior s z u x σ c (positiveTrajectoryBudget L D Q δ) * L := by
  have hθpos : 0 < θ := hT.theta_pos
  have hθle : θ ≤ 1 / 32 := hT.theta_le
  let M := positiveHullL2Budget θ prior s z u x σ c (positiveTrajectoryBudget L D Q δ)
  have hcontrol := positiveTrajectory_hull_control hT hσ hc
  have hM : 0 ≤ M := (integral_nonneg (fun y => sq_nonneg
    ‖hullLikelihood prior s z u x σ c y - 1‖)).trans hcontrol.2.1.2
  have he := actualHullMoment_apply prior s z u x hT.exp_start ha
  have hbound (v : EuclideanSpace ℝ ι) :=
    integral_sq_inner_fluctuation_le_covariance prior s z v hT.cov_start
  have hmean := hcontrol.2.2.2.2
  have hb := complex_norm_sq_le_of_directional
    (normalizedHullIntegral (Channel.posterior prior s z)
      (fun y => realEuclideanComplexification (Channel.posteriorFluctuation prior s z y))
      (trajStat prior s z u x) (trajCoeff σ c)) (mul_nonneg hM hT.scale_pos.le)
    (fun v => by
      simp_rw [he]
      exact ((hmean v).2.1).trans ((mul_le_mul_of_nonneg_left (hbound v) hM).trans_eq (by ring)))
    (fun v => by
      simp_rw [he]
      exact ((hmean v).2.2).trans ((mul_le_mul_of_nonneg_left (hbound v) hM).trans_eq (by ring)))
  exact hb.trans_eq (by dsimp only [M]; ring)
end SqrtDiffusion.RhoJ.ExpG

