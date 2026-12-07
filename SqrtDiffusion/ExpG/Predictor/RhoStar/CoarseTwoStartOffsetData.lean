import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartOffsetData
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.Execution.EulerNominalCertificates
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryTiltBudget
import SqrtDiffusion.ExpG.Parameters.CoarseTwoStartOffsetBudget
import SqrtDiffusion.ExpG.Posterior.ConvexResidualMoment
import SqrtDiffusion.ExpG.Posterior.HellingerCommonCentre
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullAnalytic
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullConvergence
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullMoments
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullCovariance
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullMeanNorm
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseAuxiliaryCollision
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseAuxiliarySegment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseFrobeniusCovariance
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullLikelihoodBound
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseInjectivitySuppliers
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryBase
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryClosure
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryHellinger
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryInduction
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryStep
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartCommonCentre
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartComparison
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartCrossDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartHull
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartMomentInputs
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartResidualMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartVertexCertificates
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Actual absolute domination and common moments for the restored Euler-offset tilt -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (CoarseTrajectoryScale)
open SqrtDiffusion.RhoStar
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : Bool → EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : ∀ i, RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 (z i) m)
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m) (a : HullIndex J)
variable (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1)
variable (hcollision : coarseAuxiliarySegment cρ prior hJ s h Cstar (k0,a) θ (z false)=
  coarseAuxiliarySegment cρ prior hJ s h Cstar (k0,a) θ (z true))
variable (n : ℕ) (hn : n≤m) (q : Fin J) (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1)
variable (u : ℂ) (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
  (directCoarseEndpoint J s h q.succ) (rhoJ cρ J))
include hg p h3 hC heps hepsL hm hk0 hθ hcollision hn hlam hu

theorem coarseTwoStart_hull_absolute_domination :
    AbsoluteHullDomination (Channel.posterior prior s (z false)) Finset.univ
      (coarseTwoStartDensity cρ prior hJ s h Cstar z n)
      (fun i => (twoStartHullWeight (hullWeightsAt J s h Cstar (rhoJ cρ J) q u) lam i).re) 2
      (coarseTwoStartHullDensity cρ prior hJ s h Cstar z n q lam u) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hd := coarseTwoStartDensity_control cρ prior hJ s h Cstar z n
  have hσ := (hullCoefficients_on_ellipse (by omega : J≠0) s p.step_pos h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) hC q hu).2.2.2
  have hw := twoStartHullWeight_sector hσ hlam
  have hc := coarseTwoStartHull_density_control cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu
  refine { measurable := (measurable_twoPointWeight _ _ (fun i => (hd i).1)).div_const _
           psi_measurable := fun i _ => (hd i).1
           psi_nonneg := fun i _ y => (hd i).2.2.1 y |>.le
           psi_integral := fun i _ => (hd i).2.2.2.1
           alpha_nonneg := fun i _ => (hw i).1
           alpha_sum := ?_
           one_le_C₁ := by norm_num
           dom_abs := Filter.Eventually.of_forall hc.2.2.2.1 }
  exact (re_sum_eq_one_of_sum_eq_one _ (sum_twoStartHullWeight _ _)).le

omit hu in
theorem coarseTwoStart_offset_tiltedMoments (hp : MemLp id 2 prior) :
    TiltedMoments (Channel.posterior prior s (z false)) Finset.univ
      (coarseTwoStartDensity cρ prior hJ s h Cstar z n)
      (coarseTwoStartStatistic prior s z lam)
      (coarseTwoStartOffsetExponent prior s h z lam u)
      ‖hullEulerOffset s h u‖ ((ϑ/5)) (coarseTwoStartOffsetBudget J d1) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hd := coarseTwoStartDensity_control cρ prior hJ s h Cstar z n
  have hUm := measurable_posteriorFluctuation (prior := prior) s (z false)
  have hinner : Measurable (fun y => ⟪coarseTwoStartResidual prior s z lam,
      Channel.posteriorFluctuation prior s (z false) y⟫) :=
    (continuous_const.inner continuous_id).measurable.comp hUm
  have hc := coarseTwoStart_convex_residual_moment cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision hp n hn lam hlam
  refine { Θ_measurable := measurable_coarseTwoStartStatistic prior s _ lam
           Θ_nonneg := coarseTwoStartStatistic_nonneg prior s _ lam
           g_measurable := measurable_const.mul hinner.complex_ofReal
           b_nonneg := norm_nonneg _
           g_bound := fun y => norm_eulerOffsetExponent_le _ _ _
           θ_pos := by positivity
           one_le_D := p.two_start_offset_budget_one
           exp_integrable := ?_
           exp_moment := ?_ }
  · intro i _
    change Integrable _ (positiveDensityLaw _ _)
    rw [←(hd i).2.2.2.2]
    exact (hc i).1
  · intro i _
    change (∫ y, _ ∂positiveDensityLaw _ _)≤_
    rw [←(hd i).2.2.2.2]
    exact (hc i).2

end SqrtDiffusion.RhoStar.ExpG

