import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartHull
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
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartComparison
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartVertexCertificates
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Genuine combined complex normalization before the common Euler-offset tilt -/
noncomputable section
open MeasureTheory Set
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
variable (z : Bool → EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : ∀ i, RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 (z i) m)
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m) (a : HullIndex J)
variable (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1)
variable (hcollision : coarseAuxiliarySegment cρ prior hJ s h Cstar (k0,a) θ (z false)=
  coarseAuxiliarySegment cρ prior hJ s h Cstar (k0,a) θ (z true))
variable (n : ℕ) (hn : n≤m) (q : Fin J) (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1)
variable (u : ℂ) (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
  (directCoarseEndpoint J s h q.succ) (rhoJ cρ J))
include hg p h3 hC heps hepsL hm hk0 hθ hcollision hn hlam hu

theorem coarseTwoStartHull_partition_control :
    ‖coarseTwoStartHullPartition cρ prior hJ s h Cstar z n q lam u-1‖≤
        12*Real.sqrt ((2+4*(J:ℝ)^2)*(25/b)) ∧
      12*Real.sqrt ((2+4*(J:ℝ)^2)*(25/b))≤1/2 ∧
      1/2≤‖coarseTwoStartHullPartition cρ prior hJ s h Cstar z n q lam u‖ := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hd := coarseTwoStartDensity_control cρ prior hJ s h Cstar z n
  have hσ := (hullCoefficients_on_ellipse (by omega : J≠0) s p.step_pos h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) hC q hu).2.2.2
  have hw := twoStartHullWeight_sector hσ hlam
  have hb := norm_twoPointPartition_sub_one_le_twelve_sqrt_card_mul
    (coarseTwoStartLaw cρ prior hJ s h Cstar z n)
    (coarseTwoStartDensity cρ prior hJ s h Cstar z n)
    (fun i => (hd i).1) (fun i => (hd i).2.1) (fun i => (hd i).2.2.1)
    (fun i => (hd i).2.2.2.1) (fun i => (hd i).2.2.2.2) (false,none) (25/b)
    (fun i => coarseTwoStart_pair_hellinger cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn (false,none) i)
    (twoStartHullWeight (hullWeightsAt J s h Cstar (rhoJ cρ J) q u) lam)
    (sum_twoStartHullWeight _ _) (fun i => (hw i).1) (fun i => (hw i).2)
  have hb' : ‖coarseTwoStartHullPartition cρ prior hJ s h Cstar z n q lam u-1‖≤
      12*Real.sqrt ((2+4*(J:ℝ)^2)*(25/b)) := by
    simpa only [coarseTwoStartHullPartition,card_coarseTwoStartFamily,Nat.cast_add,
      Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using hb
  have hs := p.two_start_hull_normalization_budget
  refine ⟨hb',hs,?_⟩
  have ht := norm_sub_le
    (coarseTwoStartHullPartition cρ prior hJ s h Cstar z n q lam u)
    (coarseTwoStartHullPartition cρ prior hJ s h Cstar z n q lam u-1)
  simp only [sub_sub_cancel,norm_one] at ht
  linarith

theorem coarseTwoStartHull_density_control :
    coarseTwoStartHullPartition cρ prior hJ s h Cstar z n q lam u≠0 ∧
      Integrable (coarseTwoStartHullDensity cρ prior hJ s h Cstar z n q lam u)
        (Channel.posterior prior s (z false)) ∧
      (∫ y, coarseTwoStartHullDensity cρ prior hJ s h Cstar z n q lam u y
        ∂Channel.posterior prior s (z false))=1 ∧
      (∀ y, ‖coarseTwoStartHullDensity cρ prior hJ s h Cstar z n q lam u y‖≤
        2*∑ i, (twoStartHullWeight (hullWeightsAt J s h Cstar (rhoJ cρ J) q u) lam i).re*
          coarseTwoStartDensity cρ prior hJ s h Cstar z n i y) ∧
      (∫ y, ‖coarseTwoStartHullDensity cρ prior hJ s h Cstar z n q lam u y‖
        ∂Channel.posterior prior s (z false))≤2 := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hd := coarseTwoStartDensity_control cρ prior hJ s h Cstar z n
  have hσ := (hullCoefficients_on_ellipse (by omega : J≠0) s p.step_pos h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) hC q hu).2.2.2
  have hw := twoStartHullWeight_sector hσ hlam
  have hsum := sum_twoStartHullWeight (hullWeightsAt J s h Cstar (rhoJ cρ J) q u) lam
  have hZ := (coarseTwoStartHull_partition_control cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu).2.2
  have hnz : coarseTwoStartHullPartition cρ prior hJ s h Cstar z n q lam u≠0 := by
    intro hz; rw [hz,norm_zero] at hZ; norm_num at hZ
  exact ⟨hnz,integrable_twoPointNormalizedDensity _ _ hsum (fun i => (hw i).1)
      (fun i => (hd i).1) (fun i => (hd i).2.1) (fun i => (hd i).2.2.1),
    integral_twoPointNormalizedDensity_eq_one _ _ hnz,
    twoPointNormalizedDensity_norm_domination _ _ hsum (fun i => (hw i).1)
      (fun i => (hd i).2.2.1) hZ,
    integral_norm_twoPointNormalizedDensity_le_two _ _ hsum (fun i => (hw i).1)
      (fun i => (hd i).1) (fun i => (hd i).2.1) (fun i => (hd i).2.2.1)
      (fun i => (hd i).2.2.2.1) hZ⟩

end SqrtDiffusion.RhoStar.ExpG

