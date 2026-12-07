import SqrtDiffusion.Algorithm.Execution.ExactCoarseTrajectoryAddress
import SqrtDiffusion.Predictor.RhoJ.CoarseHullLikelihoodBound
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDensity
import SqrtDiffusion.Predictor.RhoJ.CoarseHullReal
import SqrtDiffusion.Predictor.RhoJ.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoJ.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDomain
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoJ.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryInduction
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryStep
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryBase
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryPrefix
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryDisplacement
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryRows
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryCoefficients
import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryClosure
import SqrtDiffusion.Predictor.RhoJ.Basic
import SqrtDiffusion.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # Actual coarse finite-prefix analytic closure

The only event assumptions are actual earlier accepted/joint-good records and
genuine nominal exponential moments. All analytic, covariance, displacement and
KL conclusions are derived. P_J is a mathematical output, not an extra score row. -/
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal BigOperators Classical
namespace SqrtDiffusion.RhoJ
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Predictor Posterior Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable [RhoJOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL



/-- The actual normalized likelihood, including its integrability, has the calibrated L2 bound. -/
theorem coarseTrajectory_prefix_likelihood (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {u : ℂ} (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) :
    let H := coarseHullDensity cρ prior J s h Cstar z (coarsePriorCoefficient prior hJ s h z n) q u
    MemLp (fun y => H y-1) 2 (Channel.posterior prior s z) ∧
    (∫ y, ‖H y-1‖^2 ∂Channel.posterior prior s z) ≤
      64*interpolationRemainderConstant 2*coarseTrajectoryQ J b := by
  have hi := coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm n hn
  have hb := coarseHullDensity_l2 cρ prior J s h Cstar z _ q (by omega) p.step_pos h3 hC hi
    p.tilt_guard p.epsilon_sq_guard hu
  exact ⟨hb.1,hb.2.1.trans hb.2.2⟩

end SqrtDiffusion.RhoJ
