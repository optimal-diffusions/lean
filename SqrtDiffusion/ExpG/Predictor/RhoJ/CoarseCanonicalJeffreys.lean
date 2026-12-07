import SqrtDiffusion.Predictor.RhoJ.CoarseCanonicalJeffreys
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.Execution.EulerNominalCertificates
import SqrtDiffusion.ExpG.Parameters.CoarseJeffreysBudget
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
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullBounds
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullDomain
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullLikelihoodBound
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullMoment
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseRealJeffreys
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseRealJeffreysTime
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryBase
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryCoefficients
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryInduction
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryRows
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryStep
import SqrtDiffusion.ExpG.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # Actual good-prefix canonical Jeffreys and normalized first trace term

G_m supplies precisely P_n for n≤m. Real panels have t>s, so the retained
linear time factor cancels the apparent near-start pole. No conclusion about
P_(m+1), startup, the remaining trace terms or auxiliary injectivity is made.
-/
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal BigOperators
namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.RhoJ
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Predictor Posterior Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable [RhoJOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

/-- Both KL directions are finite before the exact two-term bound is simplified. -/
theorem coarseTrajectory_prefix_jeffreys_time (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {t : ℝ} (ht : t∈directCoarsePanel J s h q) :
    jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior t (canonicalCoarsePicard prior hJ s h n t z)) ≠ ∞ ∧
    jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior t (canonicalCoarsePicard prior hJ s h n t z)) ≤
      ENNReal.ofReal ((2/3)*((t-s)/h)*coarseTrajectoryQ J b +
        1792*(17*(t-s)*h*coarseTrajectoryDbar J b d1 h L Cstar/((2*ϑ/5)))^2) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  rw [canonicalCoarsePicard_eq_prior_hull prior hJ s h z p.step_pos n q ht]
  exact jeffreysDiv_coarseHullCurve_le_time cρ prior J s h Cstar z _ q
    (by omega) p.step_pos h3 hC
    (coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1 z m hg
      p h3 hC heps hepsL hm n hn) p.tilt_guard t ht

/-- The unchanged epsilon-square guard gives the constant 5 and retains (t−s)/h. -/
theorem coarseTrajectory_prefix_jeffreys_le (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {t : ℝ} (ht : t∈directCoarsePanel J s h q) :
    jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior t (canonicalCoarsePicard prior hJ s h n t z)) ≠ ∞ ∧
    jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior t (canonicalCoarsePicard prior hJ s h n t z)) ≤
      ENNReal.ofReal (5*interpolationRemainderConstant 2*coarseTrajectoryQ J b*((t-s)/h)) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  obtain ⟨hf,hb⟩ := coarseTrajectory_prefix_jeffreys_time cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm n hn q ht
  obtain ⟨v,hv,hvh,hl,hr⟩ := directCoarsePanel_geometry J s p.step_pos q
  have ht' : s+v≤t ∧ t≤s+v+v := by
    change directCoarseEndpoint J s h q.castSucc≤t ∧ t≤directCoarseEndpoint J s h q.succ at ht
    simpa only [hl,hr] using ht
  exact ⟨hf,hb.trans (ENNReal.ofReal_le_ofReal (p.realJeffreys_time_budget
    (by linarith) (by linarith)))⟩

/-- The actual normalized first trace term is nonnegative and uniformly bounded. -/
theorem coarseTrajectory_prefix_jeffreys_trace (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {t : ℝ} (ht : t∈directCoarsePanel J s h q) :
    0 ≤ Real.exp (t-s)/(Real.exp (t-s)-1) *
      (jeffreysDiv (Channel.posterior prior s z)
        (Channel.posterior prior t (canonicalCoarsePicard prior hJ s h n t z))).toReal ∧
    |Real.exp (t-s)/(Real.exp (t-s)-1) *
      (jeffreysDiv (Channel.posterior prior s z)
        (Channel.posterior prior t (canonicalCoarsePicard prior hJ s h n t z))).toReal| ≤
      10*interpolationRemainderConstant 2*coarseTrajectoryQ J b/h := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  obtain ⟨v,hv,hvh,hl,hr⟩ := directCoarsePanel_geometry J s p.step_pos q
  have ht' : s+v≤t ∧ t≤s+v+v := by
    change directCoarseEndpoint J s h q.castSucc≤t ∧ t≤directCoarseEndpoint J s h q.succ at ht
    simpa only [hl,hr] using ht
  have hτ : 0<t-s := by linarith
  have hτh : t-s≤h := by linarith
  have hden : 0<Real.exp (t-s)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hτ)
  have hnonneg : 0 ≤ Real.exp (t-s)/(Real.exp (t-s)-1) *
      (jeffreysDiv (Channel.posterior prior s z)
        (Channel.posterior prior t (canonicalCoarsePicard prior hJ s h n t z))).toReal :=
    mul_nonneg (div_nonneg (Real.exp_pos _).le hden.le) ENNReal.toReal_nonneg
  refine ⟨hnonneg,?_⟩
  rw [abs_of_nonneg hnonneg]
  have hC2 : 0 ≤ interpolationRemainderConstant 2 :=
    le_trans (by norm_num) one_le_interpolationRemainderConstant_two
  have hB : 0≤5*interpolationRemainderConstant 2*coarseTrajectoryQ J b*((t-s)/h) := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC2) p.Q_pos.le)
      (div_nonneg hτ.le p.step_pos.le)
  have hb := (coarseTrajectory_prefix_jeffreys_le cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm n hn q ht).2
  have hb' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal hB] at hb'
  calc
    _ ≤ (2/(t-s))*(5*interpolationRemainderConstant 2*coarseTrajectoryQ J b*((t-s)/h)) :=
      mul_le_mul (CoarseTrajectoryScale.realJeffreys_exp_ratio_le hτ hτh h3) hb'
        ENNReal.toReal_nonneg (by positivity)
    _ = _ := by field_simp; ring

end SqrtDiffusion.RhoJ.ExpG

