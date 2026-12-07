import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartVertexCertificates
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
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Individual old-row vertices retain their sharper original KL budget -/
noncomputable section
open MeasureTheory InformationTheory
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (CoarseTrajectoryScale)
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
variable (hm : m≤J) (n : ℕ) (hn : n≤m)
include hg p h3 hC heps hepsL hm hn

theorem coarseHullVertex_kl (a : Option (HullIndex J)) :
    klDiv (Channel.posterior prior s z)
      (coarseHullVertexLaw cρ prior hJ s h Cstar z n a) ≤ ENNReal.ofReal (4/b) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  cases a with
  | none => simp [coarseHullVertexLaw,coarseHullVertex]
  | some a =>
    cases n with
    | zero =>
      have hp := coarseTrajectoryGoodPrefix_prefix cρ prior hJ s h Cstar eps L b d1 z m hg p h3 heps hepsL
      have hk := hp.2.2.2
      have hb : 2/b≤4/b := div_le_div_of_nonneg_right (by norm_num) p.b_pos.le
      simpa only [coarseHullVertexLaw,coarseHullVertex,coarsePriorCoefficient,hullAuxPoint_zero] using
        hk.trans (ENNReal.ofReal_le_ofReal hb)
    | succ n =>
      let k : Fin J := ⟨n,by omega⟩
      have he : hullAuxPoint prior J s h Cstar (rhoJ cρ J) z
          (coarsePriorCoefficient prior hJ s h z (n+1)) a =
          coarsePotentialPoint cρ hJ prior s h Cstar z (k,a) := by
        rw [coarsePotentialPoint_source,←coarsePicardCoefficient_eq_potential prior hJ s h z k]
        rfl
      have hk := (coarseTrajectory_prefix_slot_certificates cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k (by dsimp [k]; omega) a).2.2.2
      simpa only [coarseHullVertexLaw,coarseHullVertex,he] using hk

theorem coarseHullVertex_hellinger (a : Option (HullIndex J)) :
    squaredHellinger (Channel.posterior prior s z)
      (coarseHullVertexLaw cρ prior hJ s h Cstar z n a) ≤ 4/b := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hk := coarseHullVertex_kl cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm n hn a
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hk
  have hb := squaredHellinger_le_finite_klDiv
    (posterior_absolutelyContinuous_posterior prior _ _ _ _) hf
  exact hb.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hk).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg (by norm_num) p.b_pos.le)))

theorem coarseHullVertex_signal_covariance (a : Option (HullIndex J)) :
    Real.sqrt (frobeniusSq (realCenteredSecondMoment
      (coarseHullVertexLaw cρ prior hJ s h Cstar z n a)
      (fun y => Real.exp s • y)))≤12*L := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hf := (coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm n hn).toTestedHyp
  cases a with
  | none => exact hf.cov_signal_start
  | some a => exact hf.cov_signal_tested (Finset.mem_univ a)

end SqrtDiffusion.RhoStar.ExpG

