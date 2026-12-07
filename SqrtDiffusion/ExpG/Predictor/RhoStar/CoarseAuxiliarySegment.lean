import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliarySegment
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.Execution.EulerNominalCertificates
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryTiltBudget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullAnalytic
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullConvergence
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullMoments
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullCovariance
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullMeanNorm
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget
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
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Literal equal-time auxiliary segments and old-prefix displacement
These are the actual source perturbations, with the original scale used once. -/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (CoarseTrajectoryScale)
open SqrtDiffusion.RhoStar
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor Parameters
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar : ℝ)

variable {H : Type*} (eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

/-- Current old row included: k0<=m, not only completed earlier auxiliary rows. -/
theorem coarseAuxPerturbation_prefix_norm (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m) (a : HullIndex J) :
    ‖coarseAuxPerturbation cρ prior hJ s h Cstar (k0,a) z‖≤coarseTrajectoryDelta J b h L Cstar := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have ht := coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm k0.val hk0
  have hd := coarsePotentialPoint_displacement_le cρ prior hJ s h z Cstar b d1 L p h3 hC k0.val ht k0 rfl a
  have he : channelPosteriorPairDisplacement prior s (s+3*h) z
      (coarsePotentialPoint cρ hJ prior s h Cstar z (k0,a))=
      coarseAuxPerturbation cρ prior hJ s h Cstar (k0,a) z := by
    unfold channelPosteriorPairDisplacement coarseAuxPerturbation eulerMap
    rw [add_sub_cancel_left]
    abel
  rwa [he] at hd

/-- Segment scaling is retained explicitly, including the Euler endpoint θ=0. -/
theorem coarseAuxPerturbation_prefix_smul_norm (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m)
    (a : HullIndex J) {θ : ℝ} (hθ : 0≤θ) :
    ‖θ • coarseAuxPerturbation cρ prior hJ s h Cstar (k0,a) z‖≤θ*coarseTrajectoryDelta J b h L Cstar := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hθ]
  exact mul_le_mul_of_nonneg_left (coarseAuxPerturbation_prefix_norm cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm k0 hk0 a) hθ

end SqrtDiffusion.RhoStar.ExpG

