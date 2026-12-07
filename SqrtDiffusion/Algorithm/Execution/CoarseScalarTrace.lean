import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryPartial
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.CoarseRealCovarianceTrace

/-! # Actual good-prefix scalar covariance trace, with its negative sign retained

Only n≤m is certified by G_m. The effective moment bound retains t−s and
uses no dimension-dependent trace estimate or positivity of DCT weights.
-/
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal BigOperators
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Posterior Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : H) (m : ℕ)
variable (hg : CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w))
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

/-- Actual first moment under the canonical posterior, with integrability. -/
theorem coarseScalarTrace_moment (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {t : ℝ} (ht : t∈directCoarsePanel J s h q) :
    Integrable (channelExpMomentStatistic prior s (z w))
      (Channel.posterior prior t (canonicalCoarsePicard prior hJ s h n t (z w))) ∧
    (∫ y, channelExpMomentStatistic prior s (z w) y
      ∂Channel.posterior prior t (canonicalCoarsePicard prior hJ s h n t (z w))) ≤
      160*(coarseTrajectoryDbar J b d1 h L Cstar+Real.log 4) := by
  rw [canonicalCoarsePicard_eq_prior_hull prior hJ s h (z w) p.step_pos n q ht]
  exact coarseHullCurve_statistic_mean prior J s h Cstar (z w) _ q (by omega) p.step_pos h3 hC
    (coarseTrajectory_prefix_induction prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg
      p h3 hC heps hepsL hm n hn) p.tilt_guard t ht

/-- Both actual covariance traces from the same accepted prefix. -/
theorem coarseScalarTrace_traces (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {t : ℝ} (ht : t∈directCoarsePanel J s h q) :
    (0≤Channel.operatorTrace (Channel.posteriorCovariance prior s (z w)) ∧
      Channel.operatorTrace (Channel.posteriorCovariance prior s (z w))≤80*coarseTrajectoryDbar J b d1 h L Cstar) ∧
    (0≤Channel.operatorTrace (Channel.posteriorCovariance prior t (canonicalCoarsePicard prior hJ s h n t (z w))) ∧
      Channel.operatorTrace (Channel.posteriorCovariance prior t (canonicalCoarsePicard prior hJ s h n t (z w)))≤
        Real.exp (t-s)^2*(160*(coarseTrajectoryDbar J b d1 h L Cstar+Real.log 4))) := by
  rw [canonicalCoarsePicard_eq_prior_hull prior hJ s h (z w) p.step_pos n q ht]
  exact coarseHullCurve_covariance_traces prior J s h Cstar (z w) _ q (by omega) p.step_pos h3 hC
    (coarseTrajectory_prefix_induction prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg
      p h3 hC heps hepsL hm n hn) p.tilt_guard t ht

/-- The original negative scalar trace contribution has an absolute time-resolved bound. -/
theorem coarseScalarTrace_panel (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {t : ℝ} (ht : t∈directCoarsePanel J s h q) :
    let v := Real.exp (t-s)
    let Ct := Channel.operatorTrace (Channel.posteriorCovariance prior t (canonicalCoarsePicard prior hJ s h n t (z w)))
    let Cs := Channel.operatorTrace (Channel.posteriorCovariance prior s (z w));
    -(v-1)/(2*v)*(Ct+v^2*Cs)≤0 ∧
    abs (-(v-1)/(2*v)*(Ct+v^2*Cs))≤2240*(t-s)*coarseTrajectoryDbar J b d1 h L Cstar := by
  dsimp only
  rw [canonicalCoarsePicard_eq_prior_hull prior hJ s h (z w) p.step_pos n q ht]
  exact coarseHullCurve_scalar_trace prior J s h Cstar (z w) _ q (by omega) p.step_pos h3 hC
    (coarseTrajectory_prefix_induction prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg
      p h3 hC heps hepsL hm n hn) p.tilt_guard t ht

/-- Actual current raw-row address and signed scalar contribution, before its own tests. -/
theorem coarseScalarTrace_raw (hm : m<J) (i j : Fin J) :
    let r := coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w
    let e := coarsePicardRawEvent m i j r
    let t := e.1.time
    let v := Real.exp (t-s)
    let Ct := Channel.operatorTrace (Channel.posteriorCovariance prior t e.1.point)
    let Cs := Channel.operatorTrace (Channel.posteriorCovariance prior s (z w));
    r.2.2[2+2*J+m*coarseRoundAllowance J+i.val*J+j.val]?=some e ∧
    -(v-1)/(2*v)*(Ct+v^2*Cs)≤0 ∧
    abs (-(v-1)/(2*v)*(Ct+v^2*Cs))≤2240*(t-s)*coarseTrajectoryDbar J b d1 h L Cstar := by
  dsimp only
  refine ⟨(coarseTrajectory_raw_row prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg
    p h3 hC heps hepsL hm i j).1,?_⟩
  have hr := coarseTrajectory_prefix_reaches prior hJ s h Cstar eps L b (16*d1) z g0 g1 gs w m hg hm
  rw [coarsePicardRawEvent_point prior hJ s h Cstar eps L (1/b) z g0 g1 gs m w hr i j,
    coarsePicardRawEvent_time prior hJ s h Cstar eps L (1/b) z g0 g1 gs m w hr i j]
  exact coarseScalarTrace_panel prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg
    p h3 hC heps hepsL hm.le m le_rfl i
    (lobattoNode_mem hJ _ _ (sub_pos.mp (directCoarsePanel_width_pos J s p.step_pos i)).le j)

end SqrtDiffusion.Algorithm.Execution
