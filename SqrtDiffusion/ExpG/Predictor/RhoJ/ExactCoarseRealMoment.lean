import SqrtDiffusion.Predictor.RhoJ.ExactCoarseRealMoment
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.Execution.CoarseTwoRowChordControl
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
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseAuxiliaryCollision
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseAuxiliarySegment
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseComplexCorrection
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseFiniteContraction
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseFrobeniusCovariance
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullBounds
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullDomain
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullLikelihoodBound
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullMoment
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseInjectivitySuppliers
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseRealJeffreys
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseRealJeffreysTime
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseRealMoment
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryBase
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryClosure
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryCoefficients
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryHellinger
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryInduction
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryRows
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryStep
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoRowChordControl
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoRowFamily
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoRowSecant
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartComparison
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartHull
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartVertexCertificates
import SqrtDiffusion.ExpG.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # Real-time exponential moment of the final exact coarse candidate

For every real time of every coarse panel, the actual Picard iterate `P_n(t)` (`n` at most the number of
certified rows) satisfies the exponential moment bound `eq:exp-moment` at `(t, P_n(t))`, with a budget
linear in `J^3 d_1`.  The proof recenters the actual hull's common-centre moment
(`coarseHullCurve_exp_statistic`) at the real point, using the displacement of the iterate from the Euler
curve, which is controlled by the proved geometric contraction.  No new hypothesis beyond the earlier-good
prefix is used.
-/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.RhoJ
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor Parameters

section Generic
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable [RhoJOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)

include hg p h3 hC heps hepsL in
/-- Whole-iterate displacement from the Euler curve is at most the auxiliary displacement budget. -/
theorem coarseTrajectory_prefix_euler_displacement (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {t : ℝ} (ht : t∈directCoarsePanel J s h q) :
    ‖canonicalCoarsePicard prior hJ s h n t z - eulerMap prior s (t-s) z‖ ≤
      4/3*coarseContractionFirstBound (J := J) h b L := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hnn : 0 ≤ coarseContractionFirstBound (J := J) h b L := by
    unfold coarseContractionFirstBound coarseTrajectoryFieldBound
    have := p.step_pos
    positivity
  have key : ∀ k : ℕ, k≤m → ‖canonicalCoarsePicard prior hJ s h k t z -
      eulerMap prior s (t-s) z‖ ≤ 4/3*(1-(1/4:ℝ)^k)*coarseContractionFirstBound (J := J) h b L := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [canonicalCoarsePicard_zero]
      simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := coarseTrajectory_prefix_contraction_real cρ prior hJ s h Cstar eps L b d1 z m
        hg p h3 hC heps hepsL hm k (by omega) q ht
      have hsplit : canonicalCoarsePicard prior hJ s h (k+1) t z - eulerMap prior s (t-s) z =
          (canonicalCoarsePicard prior hJ s h (k+1) t z - canonicalCoarsePicard prior hJ s h k t z) +
          (canonicalCoarsePicard prior hJ s h k t z - eulerMap prior s (t-s) z) := by abel
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      calc _ ≤ (1/4:ℝ)^k*coarseContractionFirstBound (J := J) h b L +
            4/3*(1-(1/4:ℝ)^k)*coarseContractionFirstBound (J := J) h b L := add_le_add h2 h1
        _ = _ := by rw [pow_succ]; ring
  refine (key n hn).trans ?_
  have : 0 ≤ (1/4:ℝ)^n := by positivity
  nlinarith

include hg p h3 hC heps hepsL in
/-- The actual real iterate has the exponential moment bound `eq:exp-moment` at every point of every
panel, derived from the starting-point common-centre moment of the actual hull by real-time
recentering. -/
theorem coarseTrajectory_prefix_real_moment (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J) {t : ℝ}
    (ht : t∈directCoarsePanel J s h q) :
    PosteriorExpMoment prior t (canonicalCoarsePicard prior hJ s h n t z) ((ϑ/60))
      (3*(coarseTrajectoryDbar J b d1 h L Cstar+Real.log 4)+
        (4/3*coarseContractionFirstBound (J := J) h b L)^2) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hfam := coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC
    heps hepsL hm n hn
  have hh := p.step_pos
  have hJ0 : J ≠ 0 := by omega
  have hcurve := canonicalCoarsePicard_eq_prior_hull prior hJ s h z hh n q ht
  obtain ⟨hi, hb⟩ := coarseHullCurve_exp_statistic cρ prior J s h Cstar z
    (coarsePriorCoefficient prior hJ s h z n) q hJ0 hh h3 hC hfam p.tilt_guard t ht
  rw [← hcurve] at hi hb
  have hDb := p.Dbar_nonneg
  have hK : 4*Real.exp (positiveTrajectoryBudget (12*L) (16*d1) (coarseTrajectoryQ J b)
      (coarseTrajectoryDelta J b h L Cstar)) =
      Real.exp (coarseTrajectoryDbar J b d1 h L Cstar+Real.log 4) := by
    rw [Real.exp_add, Real.exp_log (by norm_num)]
    unfold coarseTrajectoryDbar
    ring
  rw [hK] at hb
  have hpan := directCoarsePanel_subset_Icc hJ s hh q ht
  have hdisp := coarseTrajectory_prefix_euler_displacement cρ prior hJ s h Cstar eps L b d1 z m
    hg p h3 hC heps hepsL hm n hn q ht
  have hdisp' : ‖channelPosteriorPairDisplacement prior s t z
      (canonicalCoarsePicard prior hJ s h n t z)‖ ≤ 4/3*coarseContractionFirstBound (J := J) h b L := by
    refine le_of_eq_of_le ?_ hdisp
    unfold channelPosteriorPairDisplacement
    rw [eulerMap]
    congr 1
    abel
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hmom := posteriorExpMoment_of_common_centre prior s t z
    (canonicalCoarsePicard prior hJ s h n t z) (c₀ := (ϑ/5)) (by positivity) (by linarith)
    (by linarith) hpan.1 (coarse_scale_le_two s h hpan.2 hh h3) hdisp' hi hb
  have e : ((ϑ/5):ℝ)/12 = ϑ/60 := by ring
  rw [e] at hmom
  exact hmom

end Generic

end SqrtDiffusion.RhoJ.ExpG

