import SqrtDiffusion.Predictor.RhoStar.CoarseTwoRowChordIdentity
import SqrtDiffusion.Posterior.WeightedCovarianceControl
import SqrtDiffusion.Posterior.AbsoluteWeightedMoment
import SqrtDiffusion.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.Posterior.ChannelComplexTiltObservables
import SqrtDiffusion.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.Predictor.RhoStar.CoarseHullReal
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartHullIdentification
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartHull
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartComparison
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoStar.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartVertexCertificates
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartFamily
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliaryCollision
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliarySegment
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoStar.CoarseInjectivitySuppliers
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryClosure
import SqrtDiffusion.Predictor.RhoStar.CoarseHullLikelihoodBound
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDensity
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryInduction
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryStep
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryBase
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryPrefix
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryDisplacement
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryHellinger
import SqrtDiffusion.Predictor.RhoStar.CoarseHullHellinger
import SqrtDiffusion.Predictor.RhoStar.CoarseFrobeniusCovariance
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoRowFamily
import SqrtDiffusion.Algorithm.Execution.CoarseTwoRowChordControl
import SqrtDiffusion.Predictor.RhoStar.Basic
import SqrtDiffusion.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Genuine normalization and moments of the actual two-row chord

No strict positivity of split coefficients is used, so both real chord endpoints
are included. Polynomial moments are derived by weighted exponential domination.
-/
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace ENNReal
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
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
        Real.exp ((1/160)*channelExpMomentStatistic prior s z y))
      (Channel.posterior prior s z) := by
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
  have hden : 0<(1/80:ℝ)*min 1 (12*L) :=
    mul_pos (by norm_num) (lt_min (by norm_num) hT.scale_pos)
  have hden1 : (1/80:ℝ)*min 1 (12*L)≤1/80 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left 1 (12*L)) (by norm_num : (0:ℝ)≤1/80)
  have hlog : 0≤Real.log (16/((1/80)*min 1 (12*L))) := Real.log_nonneg (by
    rw [le_div_iff₀ hden]; linarith)
  have htheta : (1/160:ℝ)+‖hullEulerOffset s h u‖≤1/80 := by
    nlinarith [hT.one_le_budget,norm_nonneg (hullEulerOffset s h u)]
  have he := (hcontrol.2.2.1 (1/160) htheta).1
  rw [coarseTwoRow_chord_density_eq cρ prior hJ s h z Cstar p.step_pos (by linarith) rows q lam u hweight] at he
  exact he

end SqrtDiffusion.RhoStar
