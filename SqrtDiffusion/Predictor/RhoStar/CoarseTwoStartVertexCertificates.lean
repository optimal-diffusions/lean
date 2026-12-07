import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartFamily
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliaryCollision
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliarySegment
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoStar.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoStar.CoarseInjectivitySuppliers
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryClosure
import SqrtDiffusion.Predictor.RhoStar.CoarseHullLikelihoodBound
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDensity
import SqrtDiffusion.Predictor.RhoStar.CoarseHullReal
import SqrtDiffusion.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDomain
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
import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartVertexCertificates
import SqrtDiffusion.Predictor.RhoStar.Basic
import SqrtDiffusion.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Individual old-row vertices retain their sharper original KL budget -/
noncomputable section
open MeasureTheory InformationTheory
open scoped BigOperators ENNReal RealInnerProductSpace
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
variable (hm : m≤J) (n : ℕ) (hn : n≤m)
include hg p h3 hC heps hepsL hm hn

theorem coarseHullVertex_kl (a : Option (HullIndex J)) :
    klDiv (Channel.posterior prior s z)
      (coarseHullVertexLaw cρ prior hJ s h Cstar z n a) ≤ ENNReal.ofReal (4/b) := by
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
  have hf := (coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm n hn).toTestedHyp
  cases a with
  | none => exact hf.cov_signal_start
  | some a => exact hf.cov_signal_tested (Finset.mem_univ a)

end SqrtDiffusion.RhoStar
