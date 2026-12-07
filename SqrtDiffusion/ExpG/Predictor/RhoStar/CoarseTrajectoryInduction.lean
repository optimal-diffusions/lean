import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryInduction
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
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryBase
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryStep
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Finite-prefix closure from the actual accepted execution event

All trajectory, coefficient, displacement and KL conclusions are derived. Genuine
nominal exponential moments remain explicit in the retained event. -/
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal BigOperators
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (CoarseTrajectoryScale)
open SqrtDiffusion.RhoStar
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Predictor Posterior Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL


/-- No tested-family, analytic, covariance, displacement or KL oracle is assumed. -/
theorem coarseTrajectory_prefix_induction (hm : m≤J) :
    ∀ n : ℕ, n≤m → CoarseTrajectoryPriorFamily ϑ cρ prior hJ s h Cstar b d1 L z n := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  intro n
  induction n with
  | zero =>
    intro _
    exact coarseTrajectory_zero_family cρ prior hJ s h Cstar eps L b d1 z m hg p h3 heps hepsL
  | succ n ih =>
    intro hn
    let k : Fin J := ⟨n,by omega⟩
    exact coarseTrajectory_successor_family cρ prior hJ s h Cstar eps L b d1 z m hg
      p h3 hC heps hepsL k (by exact Nat.lt_of_succ_le hn) (ih (by omega))

/-- The full analytic certificate is available for P_m even before its own tests. -/
theorem coarseTrajectory_prefix_analytic (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J) :
    AnalyticOnBernsteinEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J) (coarseTrajectoryFieldBound J b L)
      (coarseHullField cρ prior J s h Cstar z (coarsePriorCoefficient prior hJ s h z n) q) :=
  canonicalCoarsePicard_analytic cρ prior hJ s h z Cstar b d1 L p h3 hC n
    (coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm n hn) q

/-- The source covariance bound holds on each whole real panel, not just its nodes. -/
theorem coarseTrajectory_prefix_covariance (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {t : ℝ} (ht : t∈directCoarsePanel J s h q) :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior t
      (canonicalCoarsePicard prior hJ s h n t z))) ≤ 7584*L :=
  canonicalCoarsePicard_covariance cρ prior hJ s h z Cstar b d1 L p h3 hC n
    (coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm n hn) q ht

/-- Original slots of every completed earlier block retain their actual displacement. -/
theorem coarseTrajectory_prefix_displacement (hm : m≤J) (k : Fin J) (hk : k.val<m) (a : HullIndex J) :
    ‖channelPosteriorPairDisplacement prior s (s+3*h) z
      (coarsePotentialPoint cρ hJ prior s h Cstar z (k,a))‖ ≤ coarseTrajectoryDelta J b h L Cstar :=
  coarsePotentialPoint_displacement_le cρ prior hJ s h z Cstar b d1 L p h3 hC k.val
    (coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k.val hk.le) k rfl a

/-- Genuine equal-time and starting KL, with no additional current moment premise. -/
theorem coarseTrajectory_prefix_slot_certificates (hm : m≤J) (k : Fin J) (hk : k.val<m) (a : HullIndex J) :
    (jeffreysDiv (Channel.posterior prior (s+3*h) (coarseTrajectoryEuler prior s h z))
      (Channel.posterior prior (s+3*h) (coarsePotentialPoint cρ hJ prior s h Cstar z (k,a)))).toReal ≤
        4*Real.sqrt 3*coarseTrajectoryDelta J b h L Cstar*Real.sqrt L ∧
    (klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s+3*h) (coarsePotentialPoint cρ hJ prior s h Cstar z (k,a)))).toReal ≤
        2/b+6*Real.sqrt 3*coarseTrajectoryDelta J b h L Cstar*Real.sqrt L ∧
    (klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s+3*h) (coarsePotentialPoint cρ hJ prior s h Cstar z (k,a)))).toReal ≤ 4/b ∧
    klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s+3*h) (coarsePotentialPoint cρ hJ prior s h Cstar z (k,a))) ≤ ENNReal.ofReal (4/b) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hp := coarseTrajectoryGoodPrefix_prefix cρ prior hJ s h Cstar eps L b d1 z m hg p h3 heps hepsL
  have ha := coarseTrajectoryGoodPrefix_aux_certificates cρ prior hJ s h Cstar eps L b d1 z m hg heps hepsL k hk a
  exact coarseTrajectory_auxiliary_kl_of_kl prior s h L b d1 Cstar z _ p h3 hp.2.2.1 ha.2.2 hp.2.2.2
    (coarseTrajectory_prefix_displacement cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k hk a)
end SqrtDiffusion.RhoStar.ExpG

