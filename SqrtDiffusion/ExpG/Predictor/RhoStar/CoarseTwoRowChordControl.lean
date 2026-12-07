import SqrtDiffusion.Predictor.RhoStar.CoarseTwoRowChordControl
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
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoRowFamily
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartComparison
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartHull
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartVertexCertificates
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Genuine normalization and moments of the actual two-row chord

No strict positivity of split coefficients is used, so both real chord endpoints
are included. Polynomial moments are derived by weighted exponential domination.
-/
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace ENNReal
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (CoarseTrajectoryScale positiveTrajectory_hull_control positiveTrajectory_hull_weightedCovarianceControl)
open SqrtDiffusion.RhoStar
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (hm : m≤J) (rows : Bool → ℕ) (hrows : ∀ side,rows side≤m)
variable (q : Fin J) (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1) (u : ℂ)
variable (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
  (directCoarseEndpoint J s h q.succ) (rhoJ cρ J))
include hg p h3 hC heps hepsL hm hrows hlam hu

/-- All covariance and integrability inputs are derived from the actual previous prefix. -/
theorem coarseTwoRow_chord_covariance :
    WeightedCovarianceControl (Channel.posterior prior s z)
      (channelComplexTiltDensity prior s z (coarseTwoRowChordParameter prior hJ s h z rows q lam u))
      (fun y => Real.exp s • y) (4*Real.exp (coarseTrajectoryDbar J b d1 h L Cstar)) (1896*L) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hT := coarseTrajectory_twoRow_family cρ prior hJ s h Cstar eps L b d1 z m
    hg p h3 hC heps hepsL hm rows hrows
  obtain ⟨_,hweight,_,hcoeff⟩ := hullCoefficients_on_ellipse (by omega : J≠0) s p.step_pos h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) hC q hu
  have hsigma := twoRowHullWeight_coefficients hcoeff hlam
  have hf := coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1 z m
    hg p h3 hC heps hepsL hm (rows false) (hrows false)
  have htilt := coarseHull_point_tilt_small cρ prior J s h Cstar z
    (coarsePriorCoefficient prior hJ s h z (rows false)) q (by omega) p.step_pos h3 hC hf p.tilt_guard hu
  have hh := positiveTrajectory_hull_weightedCovarianceControl hT hsigma htilt
  rw [coarseTwoRow_chord_density_eq cρ prior hJ s h z Cstar p.step_pos (by linarith) rows q lam u hweight] at hh
  convert hh using 1 <;> try rfl
  ring

/-- The true raw exponential is integrable and its actual partition is nonzero. -/
theorem coarseTwoRow_chord_raw_normalization :
    Integrable (fun y => Complex.exp (channelComplexTiltExponent prior s z
      (coarseTwoRowChordParameter prior hJ s h z rows q lam u) y))
      (Channel.posterior prior s z) ∧
    channelComplexTiltPartition prior s z
      (coarseTwoRowChordParameter prior hJ s h z rows q lam u)≠0 := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hcov := coarseTwoRow_chord_covariance cρ prior hJ s h Cstar eps L b d1 z m
    hg p h3 hC heps hepsL hm rows hrows q lam hlam u hu
  let param := coarseTwoRowChordParameter prior hJ s h z rows q lam u
  have hz : channelComplexTiltPartition prior s z param≠0 := by
    intro hz
    have hh := hcov.normalized
    change (∫ y, Complex.exp (channelComplexTiltExponent prior s z param y)/
      channelComplexTiltPartition prior s z param ∂Channel.posterior prior s z)=1 at hh
    simp only [hz,div_zero,integral_zero] at hh
    exact zero_ne_one hh
  refine ⟨?_,hz⟩
  apply (hcov.integrable.const_mul (channelComplexTiltPartition prior s z param)).congr
  filter_upwards [] with y
  change channelComplexTiltPartition prior s z param *
    (Complex.exp (channelComplexTiltExponent prior s z param y)/
      channelComplexTiltPartition prior s z param)=_
  exact mul_div_cancel₀ _ hz

/-- A positive weighted exponential margin is derived at every real chord point. -/
theorem coarseTwoRow_chord_weighted_exp_integrable :
    Integrable (fun y => ‖channelComplexTiltDensity prior s z
      (coarseTwoRowChordParameter prior hJ s h z rows q lam u) y‖ *
        Real.exp (((ϑ/5))*channelExpMomentStatistic prior s z y))
      (Channel.posterior prior s z) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hT := coarseTrajectory_twoRow_family cρ prior hJ s h Cstar eps L b d1 z m
    hg p h3 hC heps hepsL hm rows hrows
  obtain ⟨_,hweight,_,hcoeff⟩ := hullCoefficients_on_ellipse (by omega : J≠0) s p.step_pos h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) hC q hu
  have hsigma := twoRowHullWeight_coefficients hcoeff hlam
  have hf := coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1 z m
    hg p h3 hC heps hepsL hm (rows false) (hrows false)
  have htilt := coarseHull_point_tilt_small cρ prior J s h Cstar z
    (coarsePriorCoefficient prior hJ s h z (rows false)) q (by omega) p.step_pos h3 hC hf p.tilt_guard hu
  have hcontrol := positiveTrajectory_hull_control hT hsigma htilt
  have hden : 0<((2*ϑ/5):ℝ)*min 1 (12*L) :=
    mul_pos (by positivity) (lt_min (by norm_num) hT.scale_pos)
  have hden1 : ((2*ϑ/5):ℝ)*min 1 (12*L)≤(2*ϑ/5) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left 1 (12*L)) (by positivity : (0:ℝ)≤(2*ϑ/5))
  have hlog : 0≤Real.log (16/(((2*ϑ/5))*min 1 (12*L))) := Real.log_nonneg (by
    rw [le_div_iff₀ hden]; linarith)
  have htheta : ((ϑ/5):ℝ)+‖hullEulerOffset s h u‖≤(2*ϑ/5) := by
    nlinarith [hT.one_le_budget,norm_nonneg (hullEulerOffset s h u)]
  have he := (hcontrol.2.2.1 ((ϑ/5)) htheta).1
  rw [coarseTwoRow_chord_density_eq cρ prior hJ s h z Cstar p.step_pos (by linarith) rows q lam u hweight] at he
  exact he

end SqrtDiffusion.RhoStar.ExpG

