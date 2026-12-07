import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartOffsetData
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartResidualMoment
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoJ.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartCommonCentre
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartCrossDisplacement
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartMomentInputs
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartComparison
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartVertexCertificates
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartFamily
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliaryCollision
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliarySegment
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoJ.CoarseInjectivitySuppliers
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryClosure
import SqrtDiffusion.Predictor.RhoJ.CoarseHullLikelihoodBound
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDensity
import SqrtDiffusion.Predictor.RhoJ.CoarseHullReal
import SqrtDiffusion.Predictor.RhoJ.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoJ.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDomain
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryInduction
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryStep
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryBase
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryPrefix
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryDisplacement
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryRows
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryCoefficients
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryHellinger
import SqrtDiffusion.Predictor.RhoJ.CoarseHullHellinger
import SqrtDiffusion.Predictor.RhoJ.CoarseFrobeniusCovariance
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartHull
import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartOffsetControl
import SqrtDiffusion.Predictor.RhoJ.Basic
import SqrtDiffusion.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # Source-paid normalization of the actual combined Euler-offset likelihood -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.RhoJ
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable [RhoJOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : Bool → EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : ∀ i, RhoGood cρ prior hJ s h Cstar eps L b d1 (z i) m)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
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
        32*(‖hullEulerOffset s h u‖*coarseTwoStartOffsetBudget J d1/(1/160)) ∧
      1/2≤‖coarseTwoStartOffsetPartition cρ prior hJ s h Cstar z n q lam u‖ := by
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
  have hc := coarseTwoStart_offset_partition_control cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu hp
  have hnz : coarseTwoStartOffsetPartition cρ prior hJ s h Cstar z n q lam u≠0 := by
    intro hz
    have hh := hc.2.2
    rw [hz,norm_zero] at hh
    norm_num at hh
  exact ⟨hnz,integrable_normalizedDensity hc.1,integral_normalizedDensity hnz⟩

theorem coarseTwoStart_offset_exp_moment (hp : MemLp id 2 prior) {eta : ℝ}
    (heta : eta+‖hullEulerOffset s h u‖≤1/160) :
    Integrable (fun y => ‖coarseTwoStartOffsetDensity cρ prior hJ s h Cstar z n q lam u y‖*
      Real.exp (eta*coarseTwoStartStatistic prior s z lam y))
      (Channel.posterior prior s (z false)) ∧
    (∫ y, ‖coarseTwoStartOffsetDensity cρ prior hJ s h Cstar z n q lam u y‖*
      Real.exp (eta*coarseTwoStartStatistic prior s z lam y)
      ∂Channel.posterior prior s (z false))≤4*Real.exp (coarseTwoStartOffsetBudget J d1) := by
  have hd := coarseTwoStart_hull_absolute_domination cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu
  have ht := coarseTwoStart_offset_tiltedMoments cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn lam hlam u hp
  have hc := coarseTwoStart_offset_norm_guards p
    (coarseTwoStart_offset_scalar_bound cρ hJ s h Cstar p.step_pos h3 hC q hu)
  have h1 := (coarseTwoStartHull_density_control cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu).2.2.1
  unfold coarseTwoStartOffsetDensity coarseTwoStartOffsetWeight
  simpa only [show (2:ℝ)*2=4 by norm_num] using absolute_tilted_exp_moment hd ht hc.1 (by simpa only [show (16:ℝ)*2=32 by norm_num] using hc.2) h1 heta

end SqrtDiffusion.RhoJ
