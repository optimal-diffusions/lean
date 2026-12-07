import SqrtDiffusion.Posterior.TrajectoryNeighborhood.HullCovariance
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullAnalytic
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullConvergence
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullMoments
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullMeanNorm
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget

/-! # Exact covariance of the genuine normalized hull moments -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace
namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Posterior
variable {θ : ℝ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {s : ℝ} {z : EuclideanSpace ℝ ι} {u : κ → ℝ} {x : κ → EuclideanSpace ℝ ι}
  {L D Q δ : ℝ}

/-- The quotient covariance agrees with the integrable centered second moment. -/
theorem positiveTrajectory_covariance_eq
    (hT : PositiveTrajectoryTested θ prior s z u x L D Q δ)
    {σ : κ → ℂ} {c : ℂ} {cbar : ℝ} (hσ : HullCoefficients σ c cbar)
    (hc : 64 * ‖c‖ * (positiveTrajectoryBudget L D Q δ +
      Real.log (16 / (((2*θ/5)) * min 1 L))) ≤ (2*θ/5))
    (ha : trajCoeff σ c ∈ (trajectoryCoefficientSlab θ)) (i j : ι) :
    normalizedHullIntegral (Channel.posterior prior s z)
      (fun y => ((Channel.posteriorFluctuation prior s z y i *
        Channel.posteriorFluctuation prior s z y j : ℝ) : ℂ))
      (trajStat prior s z u x) (trajCoeff σ c) -
    (normalizedHullIntegral (Channel.posterior prior s z)
      (fun y => realEuclideanComplexification (Channel.posteriorFluctuation prior s z y))
      (trajStat prior s z u x) (trajCoeff σ c)) i *
    (normalizedHullIntegral (Channel.posterior prior s z)
      (fun y => realEuclideanComplexification (Channel.posteriorFluctuation prior s z y))
      (trajStat prior s z u x) (trajCoeff σ c)) j =
    complexCenteredSecondMoment (Channel.posterior prior s z) (hullLikelihood prior s z u x σ c)
      (Channel.posteriorFluctuation prior s z) i j := by
  have hθpos : 0 < θ := hT.theta_pos
  have hθle : θ ≤ 1 / 32 := hT.theta_le
  have hcontrol := positiveTrajectory_hull_control hT hσ hc
  have hiH := (memLp_of_memLp_sub_one hcontrol.2.1.1).integrable (by norm_num)
  have hm : AEStronglyMeasurable (fun y => realEuclideanComplexification
      (Channel.posteriorFluctuation prior s z y)) (Channel.posterior prior s z) :=
    realEuclideanComplexification.continuous.comp_aestronglyMeasurable
      (measurable_posteriorFluctuation (prior := prior) s z).aestronglyMeasurable
  have hiV := (actualHullMoment_eq_integral prior s z u x hT.exp_start hm
    (fun y => by simpa only [LinearIsometry.norm_map] using
      norm_fluctuation_le_one_add_statistic prior s z y) ha).1
  have hfirst (k : ι) : Integrable (fun y => hullLikelihood prior s z u x σ c y *
      (Channel.posteriorFluctuation prior s z y k : ℂ)) (Channel.posterior prior s z) := by
    exact (EuclideanSpace.proj (𝕜 := ℂ) k).integrable_comp hiV
  have hsecond (k l : ι) := (actualHullMoment_second prior s z u x hT.exp_start ha k l).1
  rw [(actualHullMoment_second prior s z u x hT.exp_start ha i j).2,
    actualHullMoment_apply prior s z u x hT.exp_start ha i,
    actualHullMoment_apply prior s z u x hT.exp_start ha j]
  exact (complexCenteredSecondMoment_eq_sub_rank_one _ _ hiH hfirst hsecond hcontrol.1.1 i j).symm
end SqrtDiffusion.RhoJ.ExpG

