import SqrtDiffusion.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullAnalytic
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullConvergence
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullMoments
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullMeanNorm
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget

/-! # Uniform real KL-sum and L2 budgets for the actual finite tested family -/
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Posterior
variable {θ : ℝ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {s : ℝ} {z : EuclideanSpace ℝ ι} {u : κ → ℝ} {x : κ → EuclideanSpace ℝ ι}
  {L D Q δ : ℝ}

theorem PositiveTrajectoryTested.sum_kl_toReal_le
    (hT : PositiveTrajectoryTested θ prior s z u x L D Q δ) :
    (∑ i, (InformationTheory.klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (u i) (x i))).toReal) ≤ Q := by
  have hθpos : 0 < θ := hT.theta_pos
  have hθle : θ ≤ 1 / 32 := hT.theta_le
  have hb := ENNReal.toReal_mono (ENNReal.ofReal_ne_top : ENNReal.ofReal Q ≠ ∞) hT.kl
  rw [ENNReal.toReal_ofReal hT.Q_nonneg, ENNReal.toReal_sum
    (fun i _ => klDiv_posterior_tested_ne_top prior s z u x i)] at hb
  exact hb

/-- Original-index multiplicity is retained in the KL sum. -/
theorem positiveHullL2Budget_le (hT : PositiveTrajectoryTested θ prior s z u x L D Q δ)
    {σ : κ → ℂ} {c : ℂ} {cbar : ℝ} (hσ : HullCoefficients σ c cbar)
    (heps : 3584 * (‖c‖ * positiveTrajectoryBudget L D Q δ / ((2*θ/5)))^2 ≤
      32 * interpolationRemainderConstant 2 * Q) :
    positiveHullL2Budget θ prior s z u x σ c (positiveTrajectoryBudget L D Q δ) ≤
      64 * interpolationRemainderConstant 2 * Q := by
  have hθpos : 0 < θ := hT.theta_pos
  have hθle : θ ≤ 1 / 32 := hT.theta_le
  have hC : 0 ≤ interpolationRemainderConstant 2 :=
    le_trans (by norm_num) one_le_interpolationRemainderConstant_two
  have hs : ∑ i, (σ i).re ≤ 1 := hσ.sum_re_le.trans (by norm_num)
  have hs0 : 0 ≤ ∑ i, (σ i).re := Finset.sum_nonneg (fun i _ => hσ.re_nonneg i)
  have hk0 : 0 ≤ ∑ i, (InformationTheory.klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (u i) (x i))).toReal :=
    Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  have hb := mul_le_mul hs (hT.sum_kl_toReal_le prior) hk0 (by norm_num : (0:ℝ) ≤ 1)
  have hb' := mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num : (0:ℝ)≤32) hC)
  unfold positiveHullL2Budget
  nlinarith
end SqrtDiffusion.RhoJ.ExpG

