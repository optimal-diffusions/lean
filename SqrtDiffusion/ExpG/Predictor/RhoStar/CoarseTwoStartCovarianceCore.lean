import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartCovarianceCore
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.Execution.CoarseTwoStartOffsetControl
import SqrtDiffusion.ExpG.Algorithm.Execution.EulerNominalCertificates
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryTiltBudget
import SqrtDiffusion.ExpG.Parameters.CoarseTwoStartCovarianceBudget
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
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartOffsetControl
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartOffsetData
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartOffsetStartup
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartResidualMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartSecondMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartVertexCertificates
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Post-tilt common-center covariance of the actual restored family -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (CoarseTrajectoryScale coarseTwoStart_offset_norm_guards)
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
include hg p h3 hC heps hepsL hm hk0 hθ hcollision


variable (n : ℕ) (hn : n≤m) (q : Fin J) (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1)
variable (u : ℂ)
include hn hlam

/-- A reusable actual-family adapter. Ellipse and startup callers derive these three inputs. -/
theorem coarseTwoStart_offset_common_covariance_of_absolute (hp : MemLp id 2 prior)
    (hd : AbsoluteHullDomination (Channel.posterior prior s (z false)) Finset.univ
      (coarseTwoStartDensity cρ prior hJ s h Cstar z n)
      (fun i => (twoStartHullWeight (hullWeightsAt J s h Cstar (rhoJ cρ J) q u) lam i).re) 2
      (coarseTwoStartHullDensity cρ prior hJ s h Cstar z n q lam u))
    (h1 : (∫ y, coarseTwoStartHullDensity cρ prior hJ s h Cstar z n q lam u y
      ∂Channel.posterior prior s (z false))=1)
    (hc : ‖hullEulerOffset s h u‖≤34*h^2) :
    Measurable (coarseTwoStartOffsetDensity cρ prior hJ s h Cstar z n q lam u) ∧
    Integrable (fun y => ‖coarseTwoStartOffsetDensity cρ prior hJ s h Cstar z n q lam u y‖)
      (Channel.posterior prior s (z false)) ∧
    (∫ y, ‖coarseTwoStartOffsetDensity cρ prior hJ s h Cstar z n q lam u y‖
      ∂Channel.posterior prior s (z false))≤5 ∧
    (∀ i j, Integrable (fun y =>
      ‖coarseTwoStartOffsetDensity cρ prior hJ s h Cstar z n q lam u y‖ *
      (Channel.posteriorFluctuation prior s (z false) y i *
      Channel.posteriorFluctuation prior s (z false) y j))
      (Channel.posterior prior s (z false))) ∧
    complexFrobeniusNorm (complexCenteredSecondMoment
      (Channel.posterior prior s (z false))
      (coarseTwoStartOffsetDensity cρ prior hJ s h Cstar z n q lam u)
      (Channel.posteriorFluctuation prior s (z false)))≤768*L := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have ht := coarseTwoStart_offset_tiltedMoments cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn lam hlam u hp
  have hguards := coarseTwoStart_offset_norm_guards p hc
  have hs : 16*2*(‖hullEulerOffset s h u‖*coarseTwoStartOffsetBudget J d1/((ϑ/5)))≤1/2 := by
    simpa only [show (16:ℝ)*2=32 by norm_num] using hguards.2
  have hUm := measurable_posteriorFluctuation (prior := prior) s (z false)
  have hUΘ : ∀ y, ‖Channel.posteriorFluctuation prior s (z false) y‖^2≤
      coarseTwoStartStatistic prior s z lam y := by
    intro y
    exact le_add_of_nonneg_right (abs_nonneg _)
  have hsec : ∀ i ∈ (Finset.univ : Finset (Bool × Option (HullIndex J))), ∀ j k,
      Integrable (fun y => Channel.posteriorFluctuation prior s (z false) y j *
        Channel.posteriorFluctuation prior s (z false) y k)
      (positiveWeightMeasure (Channel.posterior prior s (z false))
        (coarseTwoStartDensity cρ prior hJ s h Cstar z n i)) := by
    intro i _
    change ∀ j k, Integrable _ (positiveDensityLaw _ _)
    rw [←(coarseTwoStartDensity_control cρ prior hJ s h Cstar z n i).2.2.2.2]
    exact (coarseTwoStart_common_second_moment cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn i).1
  have hmoment : ∀ i ∈ (Finset.univ : Finset (Bool × Option (HullIndex J))),
      Real.sqrt (frobeniusSq (secondMomentMatrix
        (μ := positiveWeightMeasure (Channel.posterior prior s (z false))
          (coarseTwoStartDensity cρ prior hJ s h Cstar z n i))
        (Channel.posteriorFluctuation prior s (z false))))≤24*L := by
    intro i _
    change Real.sqrt (frobeniusSq (secondMomentMatrix (μ := positiveDensityLaw _ _) _))≤_
    rw [←(coarseTwoStartDensity_control cρ prior hJ s h Cstar z n i).2.2.2.2]
    exact (coarseTwoStart_common_second_moment cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn i).2
  have hi := absolute_tilted_covariance hd ht hguards.1 hs h1
    (Channel.posteriorFluctuation prior s (z false)) hUm hUΘ
    (by positivity [p.tolerance_pos] : 0≤24*L) hsec hmoment 0
  have hf := p.two_start_covariance_floor
  have hlog : 64*‖hullEulerOffset s h u‖*(coarseTwoStartOffsetBudget J d1 +
      Real.log (8*2/(((ϑ/5))*(1/b^2))))≤(ϑ/5) := by
    rw [p.two_start_covariance_log_identity]
    exact p.two_start_covariance_norm_guard hc
  have hcov := absolute_tilted_covariance_explicit_floor hd ht hf.1 hf.2.1 hf.2.2
    (by linarith : ((ϑ/5):ℝ)≤1) hlog hs h1
    (Channel.posteriorFluctuation prior s (z false)) hUm hUΘ hsec hmoment
  refine ⟨absolute_measurable_tilted_normalizedDensity hd ht,hi.1,?_,hi.2.2.1,?_⟩
  · exact hi.2.1.trans (by norm_num)
  · change complexFrobeniusNorm (complexCenteredSecondMoment _ _ _)≤_ at hcov ⊢
    exact hcov.trans (by nlinarith [p.tolerance_pos])

end SqrtDiffusion.RhoStar.ExpG

