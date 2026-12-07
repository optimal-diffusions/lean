import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryClosure
import SqrtDiffusion.Predictor.DirectOperatorBounds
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
import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.Predictor.RhoJ.Basic
import SqrtDiffusion.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # Actual coarse Picard correction with vanishing-at-start control

“Causal displacement” names the factor t-s and exact startup agreement. It
makes no stochastic adaptedness claim: interpolation nodes remain panelwise.
The existing logarithmic nodal operator bound is retained exactly.
-/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.RhoJ
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Predictor Posterior Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable [RhoJOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h : ℝ)

variable (Cstar eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

/-- The actual nodal array inherits its field bound from the matching panel continuation. -/
theorem coarseTrajectory_prefix_samples_bound (hm : m≤J) (n : ℕ) (hn : n≤m)
    (q j : Fin J) :
    ‖directCoarseSamples hJ s h (Channel.posteriorMean prior s z)
      (Channel.posteriorMean prior) (fun t => canonicalCoarsePicard prior hJ s h n t z) q j‖ ≤
      coarseTrajectoryFieldBound J b L := by
  let t := lobattoNode J hJ (directCoarseEndpoint J s h q.castSucc)
    (directCoarseEndpoint J s h q.succ) j
  have ht : t∈directCoarsePanel J s h q :=
    lobattoNode_mem hJ _ _ (sub_pos.mp (directCoarsePanel_width_pos J s p.step_pos q)).le j
  have he : (t:ℂ) ∈ panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J) :=
    ofReal_mem_panelEllipse (sub_pos.mp (directCoarsePanel_width_pos J s p.step_pos q)) (rhoJ_ge_one cρ J) ht
  have hς := hullTotalWeight_ne_zero_of_mem_panelEllipse s p.step_pos h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) q he
  have hi := coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm n hn
  have hb := (coarseHullField_norm_le cρ prior J s h Cstar z
    (coarsePriorCoefficient prior hJ s h z n) q (by omega) p.step_pos h3 hC hi
    p.tilt_guard p.epsilon_sq_guard he).trans p.field_bound
  rw [coarseHullField_real cρ prior J s h z (coarsePriorCoefficient prior hJ s h z n)
    q Cstar (by omega) p.step_pos (by linarith) t hς, LinearIsometry.norm_map] at hb
  unfold directCenteredField at hb
  rw [← canonicalCoarsePicard_eq_prior_hull prior hJ s h z p.step_pos n q ht] at hb
  exact hb

end SqrtDiffusion.RhoJ
