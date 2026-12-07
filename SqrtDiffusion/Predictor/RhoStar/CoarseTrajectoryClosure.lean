import SqrtDiffusion.Algorithm.Execution.ExactCoarseTrajectoryAddress
import SqrtDiffusion.Predictor.RhoStar.CoarseHullLikelihoodBound
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDensity
import SqrtDiffusion.Predictor.RhoStar.CoarseHullReal
import SqrtDiffusion.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoStar.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryInduction
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryStep
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryBase
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryPrefix
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryDisplacement
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryClosure
import SqrtDiffusion.Predictor.RhoStar.Basic
import SqrtDiffusion.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Actual coarse finite-prefix analytic closure

The only event assumptions are actual earlier accepted/joint-good records and
genuine nominal exponential moments. All analytic, covariance, displacement and
KL conclusions are derived. P_J is a mathematical output, not an extra score row. -/
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal BigOperators Classical
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Predictor Posterior Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable [RhoStarOK J cρ]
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

end SqrtDiffusion.RhoStar
