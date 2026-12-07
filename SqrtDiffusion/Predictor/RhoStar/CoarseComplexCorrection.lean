import SqrtDiffusion.Predictor.ComplexNodalBasis
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryInduction
import SqrtDiffusion.Algorithm.Execution.CanonicalSignedTrace
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoStar.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryStep
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryBase
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryPrefix
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryDisplacement
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.Predictor.RhoStar.CoarseHullReal
import SqrtDiffusion.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.Predictor.RhoStar.PanelLocalAnalyticIntegral
import SqrtDiffusion.Algorithm.Execution.CoarseComplexCorrection
import SqrtDiffusion.Predictor.RhoStar.Basic
import SqrtDiffusion.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # The actual old-row complex correction, with exact hull identification -/
noncomputable section
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open MeasureTheory Set
open Predictor Posterior Parameters
open scoped ENNReal BigOperators
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h : ℝ) (z : EuclideanSpace ℝ ι)

theorem coarseHullField_node_eq_samples (Cstar : ℝ) (hh : 0<h) (h3 : 3*h≤Real.log 2)
    (hC : 32≤Cstar) (k : ℕ) (q r : Fin J) :
    coarseHullField cρ prior J s h Cstar z (coarsePriorCoefficient prior hJ s h z k) q
      (lobattoNode J hJ (directCoarseEndpoint J s h q.castSucc)
        (directCoarseEndpoint J s h q.succ) r : ℂ)=
      coarseFieldSamplesComplex prior hJ s h z k q r := by
  let t := lobattoNode J hJ (directCoarseEndpoint J s h q.castSucc) (directCoarseEndpoint J s h q.succ) r
  have ht : t∈directCoarsePanel J s h q :=
    lobattoNode_mem hJ _ _ (sub_pos.mp (directCoarsePanel_width_pos J s hh q)).le r
  have he := ofReal_mem_panelEllipse (sub_pos.mp (directCoarsePanel_width_pos J s hh q))
    (rhoJ_ge_one cρ J) ht
  have hς := hullTotalWeight_ne_zero_of_mem_panelEllipse s hh h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) q he
  rw [coarseHullField_real cρ prior J s h z (coarsePriorCoefficient prior hJ s h z k) q Cstar
    (by omega) hh (by linarith) t hς]
  unfold coarseFieldSamplesComplex
  congr 1
  unfold directCenteredField
  rw [← canonicalCoarsePicard_eq_prior_hull prior hJ s h z hh k q ht]
  rfl

variable {H : Type*} (Cstar eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι) (w : H) (m : ℕ)
variable (hg : RhoGood cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

/-- The actual preceding row supplies the distance factor, before current auxiliary tests. -/
theorem coarseCorrectionComplex_prefix_bound (hm : m≤J) (k : ℕ) (hk : k≤m)
    (q : Fin J) {u : ℂ}
    (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) :
    ‖coarseCorrectionComplex prior hJ s h z k q u‖≤
      216*(J:ℝ)*coarseTrajectoryFieldBound J b L*‖u-(s:ℂ)‖ := by
  cases k with
  | zero =>
    change ‖(0 : EuclideanSpace ℂ ι)‖≤_
    rw [norm_zero]
    unfold coarseTrajectoryFieldBound
    positivity
  | succ k =>
    exact norm_coarseNodalIntegralC_le_of_panel_analytic cρ hJ s p.step_pos
      (coarseFieldSamplesComplex prior hJ s h z k)
      (fun j => coarseHullField cρ prior J s h Cstar z
        (coarsePriorCoefficient prior hJ s h z k) j) q
      (fun j _ => coarseTrajectory_prefix_analytic cρ prior hJ s h Cstar eps L b d1
        z m hg p h3 hC heps hepsL hm k (by omega) j)
      (fun j _ r => coarseHullField_node_eq_samples cρ prior hJ s h z Cstar p.step_pos h3 hC k j r) hu

end SqrtDiffusion.RhoStar
