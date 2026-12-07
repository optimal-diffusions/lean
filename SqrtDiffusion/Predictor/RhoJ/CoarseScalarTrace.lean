import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryPartial
import SqrtDiffusion.Predictor.RhoJ.CoarseRealCovarianceTrace
import SqrtDiffusion.Predictor.RhoJ.CoarseRealMoment
import SqrtDiffusion.Predictor.RhoJ.CoarseRealJeffreysTime
import SqrtDiffusion.Predictor.RhoJ.CoarseRealJeffreys
import SqrtDiffusion.Predictor.RhoJ.CoarseHullHellinger
import SqrtDiffusion.Predictor.RhoJ.CoarseHullLikelihoodBound
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDensity
import SqrtDiffusion.Predictor.RhoJ.CoarseHullReal
import SqrtDiffusion.Predictor.RhoJ.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoJ.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDomain
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoJ.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryInduction
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryStep
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryBase
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryPrefix
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryDisplacement
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryRows
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryCoefficients
import SqrtDiffusion.Algorithm.Execution.CoarseScalarTrace
import SqrtDiffusion.Predictor.RhoJ.Basic
import SqrtDiffusion.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # Actual good-prefix scalar covariance trace, with its negative sign retained

Only n≤m is certified by G_m. The effective moment bound retains t−s and
uses no dimension-dependent trace estimate or positivity of DCT weights.
-/
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal BigOperators
namespace SqrtDiffusion.RhoJ
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Predictor Posterior Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable [RhoJOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

/-- Both actual covariance traces from the same accepted prefix. -/
theorem coarseScalarTrace_traces (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {t : ℝ} (ht : t∈directCoarsePanel J s h q) :
    (0≤Channel.operatorTrace (Channel.posteriorCovariance prior s z) ∧
      Channel.operatorTrace (Channel.posteriorCovariance prior s z)≤80*coarseTrajectoryDbar J b d1 h L Cstar) ∧
    (0≤Channel.operatorTrace (Channel.posteriorCovariance prior t (canonicalCoarsePicard prior hJ s h n t z)) ∧
      Channel.operatorTrace (Channel.posteriorCovariance prior t (canonicalCoarsePicard prior hJ s h n t z))≤
        Real.exp (t-s)^2*(160*(coarseTrajectoryDbar J b d1 h L Cstar+Real.log 4))) := by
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
    abs (-(v-1)/(2*v)*(Ct+v^2*Cs))≤2240*(t-s)*coarseTrajectoryDbar J b d1 h L Cstar := by
  dsimp only
  rw [canonicalCoarsePicard_eq_prior_hull prior hJ s h z p.step_pos n q ht]
  exact coarseHullCurve_scalar_trace cρ prior J s h Cstar z _ q (by omega) p.step_pos h3 hC
    (coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1 z m hg
      p h3 hC heps hepsL hm n hn) p.tilt_guard t ht

end SqrtDiffusion.RhoJ
