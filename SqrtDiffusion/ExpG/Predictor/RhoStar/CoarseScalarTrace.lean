import SqrtDiffusion.Predictor.RhoStar.CoarseScalarTrace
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
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.RealHullJeffreys
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullLikelihoodBound
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseRealCovarianceTrace
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseRealJeffreys
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseRealJeffreysTime
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseRealMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryBase
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryInduction
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryStep
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Actual good-prefix scalar covariance trace, with its negative sign retained

Only n≤m is certified by G_m. The effective moment bound retains t−s and
uses no dimension-dependent trace estimate or positivity of DCT weights.
-/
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

/-- Both actual covariance traces from the same accepted prefix. -/
theorem coarseScalarTrace_traces (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {t : ℝ} (ht : t∈directCoarsePanel J s h q) :
    (0≤Channel.operatorTrace (Channel.posteriorCovariance prior s z) ∧
      Channel.operatorTrace (Channel.posteriorCovariance prior s z)≤5/(2*ϑ)*coarseTrajectoryDbar J b d1 h L Cstar) ∧
    (0≤Channel.operatorTrace (Channel.posteriorCovariance prior t (canonicalCoarsePicard prior hJ s h n t z)) ∧
      Channel.operatorTrace (Channel.posteriorCovariance prior t (canonicalCoarsePicard prior hJ s h n t z))≤
        Real.exp (t-s)^2*(5/ϑ*(coarseTrajectoryDbar J b d1 h L Cstar+Real.log 4))) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  rw [canonicalCoarsePicard_eq_prior_hull prior hJ s h z p.step_pos n q ht]
  exact coarseHullCurve_covariance_traces cρ prior J s h Cstar z _ q (by omega) p.step_pos h3 hC
    (coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1 z m hg
      p h3 hC heps hepsL hm n hn) p.tilt_guard t ht

/-- The original negative scalar trace contribution has an absolute time-resolved bound. -/
theorem coarseScalarTrace_panel (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {t : ℝ} (ht : t∈directCoarsePanel J s h q) :
    let v := Real.exp (t-s)
    let Ct := Channel.operatorTrace (Channel.posteriorCovariance prior t (canonicalCoarsePicard prior hJ s h n t z))
    let Cs := Channel.operatorTrace (Channel.posteriorCovariance prior s z);
    -(v-1)/(2*v)*(Ct+v^2*Cs)≤0 ∧
    abs (-(v-1)/(2*v)*(Ct+v^2*Cs))≤70/ϑ*(t-s)*coarseTrajectoryDbar J b d1 h L Cstar := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  dsimp only
  rw [canonicalCoarsePicard_eq_prior_hull prior hJ s h z p.step_pos n q ht]
  exact coarseHullCurve_scalar_trace cρ prior J s h Cstar z _ q (by omega) p.step_pos h3 hC
    (coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1 z m hg
      p h3 hC heps hepsL hm n hn) p.tilt_guard t ht

end SqrtDiffusion.RhoStar.ExpG

