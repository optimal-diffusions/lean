import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartOffsetControl
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.Execution.CoarseTwoStartOffsetControl
import SqrtDiffusion.ExpG.Algorithm.Execution.EulerNominalCertificates
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryTiltBudget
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
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartOffsetData
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartResidualMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartVertexCertificates
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Source-paid normalization of the actual combined Euler-offset likelihood -/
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
variable (n : ℕ) (hn : n≤m) (q : Fin J) (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1)
variable (u : ℂ) (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
  (directCoarseEndpoint J s h q.succ) (rhoJ cρ J))
include hg p h3 hC heps hepsL hm hk0 hθ hcollision hn hlam hu

theorem coarseTwoStart_offset_partition_control (hp : MemLp id 2 prior) :
    Integrable (coarseTwoStartOffsetWeight cρ prior hJ s h Cstar z n q lam u)
      (Channel.posterior prior s (z false)) ∧
      ‖coarseTwoStartOffsetPartition cρ prior hJ s h Cstar z n q lam u-1‖≤
        32*(‖hullEulerOffset s h u‖*coarseTwoStartOffsetBudget J d1/((ϑ/5))) ∧
      1/2≤‖coarseTwoStartOffsetPartition cρ prior hJ s h Cstar z n q lam u‖ := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hd := coarseTwoStart_hull_absolute_domination cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu
  have ht := coarseTwoStart_offset_tiltedMoments cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn lam hlam u hp
  have hc := coarseTwoStart_offset_norm_guards p
    (coarseTwoStart_offset_scalar_bound cρ hJ s h Cstar p.step_pos h3 hC q hu)
  have h1 := (coarseTwoStartHull_density_control cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu).2.2.1
  unfold coarseTwoStartOffsetPartition coarseTwoStartOffsetWeight
  simpa only [show (16:ℝ)*2=32 by norm_num] using absolute_tilted_partition_control hd ht hc.1 (by simpa only [show (16:ℝ)*2=32 by norm_num] using hc.2) h1

theorem coarseTwoStart_offset_normalized (hp : MemLp id 2 prior) :
    coarseTwoStartOffsetPartition cρ prior hJ s h Cstar z n q lam u≠0 ∧
      Integrable (coarseTwoStartOffsetDensity cρ prior hJ s h Cstar z n q lam u)
        (Channel.posterior prior s (z false)) ∧
      (∫ y, coarseTwoStartOffsetDensity cρ prior hJ s h Cstar z n q lam u y
        ∂Channel.posterior prior s (z false))=1 := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hc := coarseTwoStart_offset_partition_control cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu hp
  have hnz : coarseTwoStartOffsetPartition cρ prior hJ s h Cstar z n q lam u≠0 := by
    intro hz
    have hh := hc.2.2
    rw [hz,norm_zero] at hh
    norm_num at hh
  exact ⟨hnz,integrable_normalizedDensity hc.1,integral_normalizedDensity hnz⟩

theorem coarseTwoStart_offset_exp_moment (hp : MemLp id 2 prior) {eta : ℝ}
    (heta : eta+‖hullEulerOffset s h u‖≤(ϑ/5)) :
    Integrable (fun y => ‖coarseTwoStartOffsetDensity cρ prior hJ s h Cstar z n q lam u y‖*
      Real.exp (eta*coarseTwoStartStatistic prior s z lam y))
      (Channel.posterior prior s (z false)) ∧
    (∫ y, ‖coarseTwoStartOffsetDensity cρ prior hJ s h Cstar z n q lam u y‖*
      Real.exp (eta*coarseTwoStartStatistic prior s z lam y)
      ∂Channel.posterior prior s (z false))≤4*Real.exp (coarseTwoStartOffsetBudget J d1) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hd := coarseTwoStart_hull_absolute_domination cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu
  have ht := coarseTwoStart_offset_tiltedMoments cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn lam hlam u hp
  have hc := coarseTwoStart_offset_norm_guards p
    (coarseTwoStart_offset_scalar_bound cρ hJ s h Cstar p.step_pos h3 hC q hu)
  have h1 := (coarseTwoStartHull_density_control cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu).2.2.1
  unfold coarseTwoStartOffsetDensity coarseTwoStartOffsetWeight
  simpa only [show (2:ℝ)*2=4 by norm_num] using absolute_tilted_exp_moment hd ht hc.1 (by simpa only [show (16:ℝ)*2=32 by norm_num] using hc.2) h1 heta

end SqrtDiffusion.RhoStar.ExpG

